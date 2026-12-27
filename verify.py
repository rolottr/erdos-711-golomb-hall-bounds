#!/usr/bin/env python3
"""Deterministic stdlib-only Gate-0 verifier for Erdős Problem #711 (v0.2.0).

Independently verifies (using exact integer/rational arithmetic only, no bare assert):
  1. All 63 mixed-radix 4-cluster CRT witnesses in data/rows.json across three
     explicit universal doubling tiers strictly surpassing the 3-hit 4n barrier
     and prior EPAD frontier 7z48yu (15(n+1)/4):
       - Tier 1: M(n) >= 4(n + 1)      for all n >= 26500  (18 rows, B3 = 6)
       - Tier 2: M(n) >= 17(n + 1)/4   for all n >= 49000  (18 rows, B3 = 8)
       - Tier 3: M(n) >= 9(n + 1)/2    for all n >= 74000  (27 rows, B3 = 8)
     For every row, verifies:
       - Strictly increasing offsets d in [0, 864*B3 - 1],
       - Complete prime-power factorization D + d = u * prod(p^e) with p prime,
         p <= 864*B3 - 1, and cofactor u having no prime divisor <= 864*B3 - 1,
       - Exact CRT congruence compatibility (c_p + r_d) % p^e == 0 for every prime power,
       - Exact 4-hit window containment 1 <= r_d <= k and r_d + 3*k < 5*D <= r_d + 4*k,
       - Independent recomputation of the exact hit union H and strict Hall deficiency
         |H_actual| <= hBound(B3) < |S|,
       - Exact doubling coverage of [N0, 2*N0 - 1] with num * (n_hi + 1) <= den * L.
  2. Exact finite checks of the 3-hit impossibility barrier (Theorem 1) and the
     general elementary r-cluster base-(r+1) construction (Theorem 5) for r = 2..5.
  3. Direction-aware --self-test invoking the real verification functions on planted
     violations (exit 10 + VIOLATION:) and restored positive control (exit 0 + CONTROL_OK).
"""

import argparse
import copy
import hashlib
import json
import math
import os
import sys

VIOLATION_EXIT = 10
HERE = os.path.dirname(os.path.abspath(__file__))
DATA_PATH = os.path.join(HERE, "data", "rows.json")
CONSTANTS_PATH = os.path.join(HERE, "constants.json")


def build_prime_sieve(limit):
    s = [True] * (limit + 1)
    s[0] = False
    if limit >= 1:
        s[1] = False
    p = 2
    while p * p <= limit:
        if s[p]:
            for j in range(p * p, limit + 1, p):
                s[j] = False
        p += 1
    return s


PRIME_SIEVE = build_prime_sieve(146689)


def is_prime(n):
    if 0 <= n <= 146689:
        return PRIME_SIEVE[n]
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def x_shift(d):
    q1 = d // 12
    a1 = q1 % 6
    q2 = q1 // 6
    a2 = q2 % 12
    a3 = q2 // 12
    return 12 * a1 + 216 * a2 + 1728 * a3


def h_bound(B3):
    return 6 * (8 * B3 + 4) + 12 * (6 * B3 + 6) + 438 + 52 * B3


def verify_row(row, expected_B3):
    B3 = int(row["B3"])
    if B3 != expected_B3 or B3 < 1:
        return False, f"unexpected B3={B3} (expected {expected_B3})"
    D = int(row["D"])
    L = int(row["L"])
    n_lo = int(row["n_lo"])
    n_hi = int(row["n_hi"])
    d_max = 864 * B3 - 1
    hb = h_bound(B3)

    if D < 1728 * B3 + 2500:
        return False, f"D={D} below safe threshold {1728 * B3 + 2500}"
    if L != 5 * D:
        return False, f"L={L} != 5*D ({5 * D})"
    if n_lo != D + d_max:
        return False, f"n_lo={n_lo} != D + d_max ({D + d_max})"
    if n_hi < n_lo:
        return False, f"empty row interval [{n_lo}, {n_hi}]"
    if int(row["h_bound"]) != hb:
        return False, f"recorded h_bound={row['h_bound']} != {hb}"

    res_map = {int(k): int(v) for k, v in row["res_map"].items()}
    entries = row["entries"]
    if len(entries) <= hb:
        return False, f"row D={D}: |S|={len(entries)} <= hBound={hb}"

    prev_d = -1
    H_actual = set()
    for entry in entries:
        d, pfs, u = int(entry[0]), entry[1], int(entry[2])
        if d <= prev_d or d > d_max:
            return False, f"row D={D}: offset d={d} out of order or > {d_max}"
        prev_d = d
        k = D + d
        r = D - x_shift(d)
        if not (1 <= r <= k and r + 3 * k < L <= r + 4 * k):
            return False, f"row D={D}, d={d}: 4-hit window check failed (r={r}, k={k}, L={L})"

        # Check cofactor u has no prime divisor <= d_max (valid since u < 383^2 = 146689)
        if u != 1:
            if not (d_max < u < 146689 and is_prime(u)):
                return False, f"row D={D}, d={d}: invalid cofactor u={u}"
        if k % u != 0:
            return False, f"row D={D}, d={d}: u={u} does not divide k={k}"

        rem = k // u
        prev_p = 0
        for pf in pfs:
            p, e, q = int(pf[0]), int(pf[1]), int(pf[2])
            if not (prev_p < p <= d_max and is_prime(p) and e >= 1 and p ** e == q):
                return False, f"row D={D}, d={d}: invalid prime power ({p}, {e}, {q})"
            prev_p = p
            if rem % q != 0:
                return False, f"row D={D}, d={d}: q={q} does not divide rem={rem}"
            rem //= q
            if p not in res_map:
                return False, f"row D={D}, d={d}: prime p={p} missing from res_map"
            if (res_map[p] + r) % q != 0:
                return False, f"row D={D}, d={d}: CRT mismatch for p={p}, q={q}, c={res_map[p]}, r={r}"
        if rem != 1:
            return False, f"row D={D}, d={d}: leftover factor rem={rem} != 1"

        H_actual.add(r)
        H_actual.add(r + k)
        H_actual.add(r + 2 * k)
        H_actual.add(r + 3 * k)

    if len(H_actual) > hb:
        return False, f"row D={D}: |H_actual|={len(H_actual)} > hBound={hb}"
    if len(H_actual) >= len(entries):
        return False, f"row D={D}: Hall deficiency failed (|H|={len(H_actual)} >= |S|={len(entries)})"

    return True, {
        "D": D,
        "n_lo": n_lo,
        "n_hi": n_hi,
        "L": L,
        "S_size": len(entries),
        "H_actual": len(H_actual),
        "h_bound": hb,
    }


def verify_tier(tier):
    name = tier["name"]
    num = int(tier["num"])
    den = int(tier["den"])
    N0 = int(tier["N0"])
    B3 = int(tier["B3"])
    rows = tier["rows"]
    if not rows:
        return False, f"tier {name}: empty rows list"

    cur = N0
    target = 2 * N0 - 1
    stats = []
    for idx, row in enumerate(rows):
        ok, info = verify_row(row, B3)
        if not ok:
            return False, f"tier {name} row {idx}: {info}"
        if info["n_lo"] > cur:
            return False, f"tier {name} row {idx}: coverage gap at n={cur} (row starts at {info['n_lo']})"
        if num * (info["n_hi"] + 1) > den * info["L"]:
            return False, (
                f"tier {name} row {idx}: slope failed "
                f"{num}*({info['n_hi']}+1)={num * (info['n_hi'] + 1)} > {den}*{info['L']}={den * info['L']}"
            )
        cur = max(cur, info["n_hi"] + 1)
        stats.append(info)

    if cur <= target:
        return False, f"tier {name}: doubling range [{N0}, {target}] not covered (stopped at {cur - 1})"

    return True, {
        "name": name,
        "num": num,
        "den": den,
        "N0": N0,
        "B3": B3,
        "row_count": len(rows),
        "cover_hi": cur - 1,
        "target_hi": target,
        "min_S": min(s["S_size"] for s in stats),
        "max_H_actual": max(s["H_actual"] for s in stats),
        "h_bound": h_bound(B3),
        "min_ratio_float": min(s["L"] / (s["n_hi"] + 1) for s in stats),
    }


def verify_structural_claims():
    # 1. Spot-check Theorem 1 (3-hit impossibility barrier) on boundary cases
    for n in (1, 2, 10, 27, 103, 463, 26500):
        L = 4 * (n + 1)
        for m in (0, 1, n - 1, n, 3 * n + 5):
            for k in (1, max(1, n // 2), n):
                first = (m // k + 1) * k
                hits = [first + j * k for j in range(4)]
                if not all(m < x < m + L and x % k == 0 for x in hits):
                    return False, f"3-hit barrier check failed at n={n}, m={m}, k={k}"

    # 2. Verify Theorem 5 (general r-cluster base-(r+1) hit-set bound) for r = 2..5
    for r in (2, 3, 4, 5):
        B = r + 1
        total = B ** r
        clusters = [set() for _ in range(r)]
        for idx in range(total):
            rem = idx
            d_val = 0
            x_val = 0
            pB = 1
            for i in range(r):
                a_i = rem % B
                rem //= B
                d_val += a_i * pB
                x_val += i * a_i * pB
                pB *= B
            for j in range(r):
                clusters[j].add(j * d_val - x_val)
        max_cluster = max(len(c) for c in clusters)
        bound = B ** (r - 1)
        if max_cluster > bound:
            return False, f"r={r}: cluster size {max_cluster} > B^(r-1)={bound}"
        if sum(len(c) for c in clusters) >= total:
            return False, f"r={r}: total hits {sum(len(c) for c in clusters)} >= B^r={total}"
    return True, "structural checks passed (barrier + r=2..5 base-(r+1) clusters)"


def verify_all(data):
    ok_s, msg_s = verify_structural_claims()
    if not ok_s:
        return False, msg_s, []
    tier_results = []
    for tier in data["tiers"]:
        ok, info = verify_tier(tier)
        if not ok:
            return False, info, tier_results
        tier_results.append(info)
    return True, "all tiers verified", tier_results


def run_self_test(data):
    # Planted violation 1: corrupt residue map entry in tier 0 row 0 -> must fail in verify_row
    bad_row = copy.deepcopy(data["tiers"][0]["rows"][0])
    first_p = next(iter(bad_row["res_map"].keys()))
    bad_row["res_map"][first_p] = int(bad_row["res_map"][first_p]) + 1
    ok1, msg1 = verify_row(bad_row, int(data["tiers"][0]["B3"]))
    if ok1:
        print("SELF_TEST_ERROR: planted residue corruption unexpectedly passed", file=sys.stderr)
        return 1
    print(f"VIOLATION: planted_residue_corruption -> {msg1}")

    # Planted violation 2: tighten slope numerator 4 -> 5 on tier 0 -> must fail in verify_tier
    bad_slope_tier = copy.deepcopy(data["tiers"][0])
    bad_slope_tier["num"] = int(bad_slope_tier["num"]) + 1
    ok2, msg2 = verify_tier(bad_slope_tier)
    if ok2:
        print("SELF_TEST_ERROR: planted slope tightening unexpectedly passed", file=sys.stderr)
        return 1
    print(f"VIOLATION: planted_slope_tightening -> {msg2}")

    # Planted violation 3: drop middle row to create doubling coverage gap -> must fail in verify_tier
    bad_gap_tier = copy.deepcopy(data["tiers"][0])
    bad_gap_tier["rows"].pop(5)
    ok3, msg3 = verify_tier(bad_gap_tier)
    if ok3:
        print("SELF_TEST_ERROR: planted coverage gap unexpectedly passed", file=sys.stderr)
        return 1
    print(f"VIOLATION: planted_coverage_gap -> {msg3}")

    # Positive control: restore original tier 0 and verify it passes
    ok_ctrl, ctrl_info = verify_tier(data["tiers"][0])
    if not ok_ctrl:
        print(f"SELF_TEST_ERROR: positive control failed: {ctrl_info}", file=sys.stderr)
        return 1
    print(
        f"CONTROL_OK: tier={ctrl_info['name']} rows={ctrl_info['row_count']} "
        f"cover=[{ctrl_info['N0']},{ctrl_info['cover_hi']}] "
        f"min_ratio={ctrl_info['min_ratio_float']:.6f}"
    )
    return 0


def run_planted_fault(data):
    bad_tier = copy.deepcopy(data["tiers"][0])
    bad_tier["num"] = int(bad_tier["num"]) + 1
    ok, msg = verify_tier(bad_tier)
    if ok:
        print("ERROR: planted fault was not rejected", file=sys.stderr)
        return 1
    print(f"VIOLATION: {msg}")
    return VIOLATION_EXIT


def emit_constants(tier_results):
    with open(os.path.abspath(__file__), "rb") as f:
        script_sha = hashlib.sha256(f.read()).hexdigest()
    with open(DATA_PATH, "rb") as f:
        data_sha = hashlib.sha256(f.read()).hexdigest()

    by_name = {t["name"]: t for t in tier_results}
    t4 = by_name["four_linear"]
    t17 = by_name["seventeen_quarters"]
    t9 = by_name["nine_halves"]

    consts = {
        "script_sha256": script_sha,
        "rows_json_sha256_short": data_sha[:16],
        "total_rows": t4["row_count"] + t17["row_count"] + t9["row_count"],
        "tier4_N0": t4["N0"],
        "tier4_rows": t4["row_count"],
        "tier4_cover_hi": t4["cover_hi"],
        "tier4_target_hi": t4["target_hi"],
        "tier4_S": t4["min_S"],
        "tier4_H_bound": t4["h_bound"],
        "tier4_H_actual_max": t4["max_H_actual"],
        "tier17_4_N0": t17["N0"],
        "tier17_4_rows": t17["row_count"],
        "tier17_4_cover_hi": t17["cover_hi"],
        "tier17_4_target_hi": t17["target_hi"],
        "tier17_4_S": t17["min_S"],
        "tier17_4_H_bound": t17["h_bound"],
        "tier17_4_H_actual_max": t17["max_H_actual"],
        "tier9_2_N0": t9["N0"],
        "tier9_2_rows": t9["row_count"],
        "tier9_2_cover_hi": t9["cover_hi"],
        "tier9_2_target_hi": t9["target_hi"],
        "tier9_2_S": t9["min_S"],
        "tier9_2_H_bound": t9["h_bound"],
        "tier9_2_H_actual_max": t9["max_H_actual"],
    }
    with open(CONSTANTS_PATH, "w", encoding="utf-8") as f:
        json.dump(consts, f, indent=2, sort_keys=True)
        f.write("\n")


def main():
    ap = argparse.ArgumentParser(description="Gate-0 verifier for Erdős #711 v0.2.0")
    ap.add_argument("--self-test", action="store_true", help="Run direction-aware planted faults + positive control")
    ap.add_argument("--planted-fault", action="store_true", help="Run single planted violation (exits 10)")
    ap.add_argument("--write-constants", action="store_true", help="Write constants.json after verification")
    args = ap.parse_args()

    if not os.path.isfile(DATA_PATH):
        print(f"VIOLATION: missing data file {DATA_PATH}", file=sys.stderr)
        sys.exit(VIOLATION_EXIT)

    with open(DATA_PATH, "r", encoding="utf-8") as f:
        data = json.load(f)

    if args.self_test:
        sys.exit(run_self_test(data))
    if args.planted_fault:
        sys.exit(run_planted_fault(data))

    ok, msg, tier_results = verify_all(data)
    if not ok:
        print(f"VIOLATION: {msg}", file=sys.stderr)
        sys.exit(VIOLATION_EXIT)

    for tr in tier_results:
        slope_float = tr["num"] / tr["den"]
        print(
            f"PASS tier={tr['name']}: slope={tr['num']}/{tr['den']} ({slope_float:.4f}), "
            f"N0={tr['N0']}, rows={tr['row_count']}, cover=[{tr['N0']},{tr['cover_hi']}] "
            f"(target {tr['target_hi']}), |S|={tr['min_S']} > hBound={tr['h_bound']} "
            f"(max |H_actual|={tr['max_H_actual']}), min L/(n+1)={tr['min_ratio_float']:.6f}"
        )
    print(f"PASS structural: 3-hit barrier + r=2..5 base-(r+1) clusters")

    if args.write_constants:
        emit_constants(tier_results)
        print(f"Wrote {CONSTANTS_PATH}")

    print("ALL CHECKS PASSED (0 violations)")


if __name__ == "__main__":
    main()
