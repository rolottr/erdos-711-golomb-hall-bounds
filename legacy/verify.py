#!/usr/bin/env python3
"""Deterministic stdlib-only verifier for Erdős Problem #711 Golomb-ruler Hall obstructions.

Verifies:
  1. All 10 explicit Hall-deficient windows in data/witnesses.json:
     - Exact arbitrary-precision integer divisibility of a + j by every k in S
       across the entire consecutive window j in {0, ..., t - 1}, confirming the
       exact set of hit positions H satisfies |H| < |S| (proving f(n, a-1) >= t + 2,
       hence M(n) >= t + 2 by Hall's Marriage Theorem).
     - Independent full bipartite maximum-matching check on small witnesses
       (n = 27: matching = 26 < 27; n = 39: matching = 38 < 39).
  2. Exact verification of the finite algebraic hypotheses of the unconditional
     Golomb-ruler + primorial-wheel theorem M(n) >= 4n - 204 * 47# + 5 for all
     n >= 101 * 47# + 1 (X = {0, 1, 4, 10, 18, 23, 25}, |X - X| = 43 > 42 = 2|X| + |X + X|,
     max |d1 - d2| = 50, every prime <= 50 divides 47#, and exact window margin constants
     min(y - 3x) = -75, min(3y - x) = -25).

Uses exact integer arithmetic only and raises explicit SystemExit codes (never bare assert).
"""

import argparse
import hashlib
import json
import math
import os
import sys

VIOLATION_EXIT = 10


def is_prime(m):
    if m < 2:
        return False
    if m % 2 == 0:
        return m == 2
    d = 3
    while d * d <= m:
        if m % d == 0:
            return False
        d += 2
    return True


def max_bipartite_matching(n, a, t):
    """Exact maximum matching between moduli {1..n} and positions {a, ..., a+t-1}."""
    adj = [[] for _ in range(n + 1)]
    for k in range(1, n + 1):
        rem = a % k
        j = 0 if rem == 0 else (k - rem)
        while j < t:
            adj[k].append(j)
            j += k
    match_r = [-1] * t

    def dfs(u, vis):
        for v in adj[u]:
            if not vis[v]:
                vis[v] = True
                if match_r[v] == -1 or dfs(match_r[v], vis):
                    match_r[v] = u
                    return True
        return False

    matched = 0
    for k in range(n, 0, -1):
        vis = [False] * t
        if dfs(k, vis):
            matched += 1
    return matched


def verify_witness(entry):
    label = entry["label"]
    n = int(entry["n"])
    t = int(entry["t"])
    mlb = int(entry["M_lower_bound"])
    if mlb != t + 2:
        return False, f"{label}: M_lower_bound {mlb} != t + 2 ({t + 2})"

    a_str = entry["a"]
    if not isinstance(a_str, str) or not a_str.isdigit():
        return False, f"{label}: invalid positive integer string for a"
    a = int(a_str)
    if a <= 0:
        return False, f"{label}: a must be positive"

    S = entry["S"]
    if not isinstance(S, list) or len(S) < 2:
        return False, f"{label}: invalid Hall set S"
    if len(S) != len(set(S)) or min(S) < 1 or max(S) > n:
        return False, f"{label}: S must contain distinct integers in [1, {n}]"

    # Compute exact set of hit positions j in [0, t-1] such that some k in S divides a + j
    H_computed = set()
    for k in S:
        rem = a % k
        j = 0 if rem == 0 else (k - rem)
        while j < t:
            H_computed.add(j)
            j += k

    H_sorted = sorted(H_computed)
    if len(H_sorted) >= len(S):
        return False, f"{label}: Hall deficiency failed (|H|={len(H_sorted)} >= |S|={len(S)})"
    if H_sorted != entry["H"]:
        return False, f"{label}: recorded H mismatch (computed {len(H_sorted)} vs recorded {len(entry['H'])})"

    # For small n <= 50, also independently compute full bipartite matching across ALL 1..n
    bm = None
    if n <= 50:
        bm = max_bipartite_matching(n, a, t)
        if bm >= n:
            return False, f"{label}: full bipartite matching succeeded ({bm} >= {n})"

    return True, {
        "label": label,
        "n": n,
        "t": t,
        "M_lb": mlb,
        "S_size": len(S),
        "H_size": len(H_sorted),
        "ratio": mlb / n,
        "gain_over_3n_17": mlb - (3 * n - 17),
        "a_digits": len(a_str),
        "bipartite_matching": bm,
    }


def verify_unconditional_theorem():
    """Verify every finite algebraic hypothesis of the Golomb-ruler + 47# theorem."""
    X = [0, 1, 4, 10, 18, 23, 25]
    L = max(X)
    sums = {x + y for x in X for y in X}
    diffs = {y - x for x in X for y in X}
    if len(X) != 7 or L != 25:
        return False, "G7 ruler mismatch", None
    if len(sums) != 28 or len(diffs) != 43:
        return False, f"G7 sum/diff size mismatch: |X+X|={len(sums)}, |X-X|={len(diffs)}", None
    h_bound = 2 * len(X) + len(sums)
    if len(diffs) <= h_bound:
        return False, f"G7 deficiency failed: {len(diffs)} <= {h_bound}", None

    # Every prime <= 2L = 50 must divide W = 47#
    primes_le_50 = [p for p in range(2, 2 * L + 1) if is_prime(p)]
    W = 1
    for p in primes_le_50:
        W *= p
    if primes_le_50[-1] != 47 or W != 614889782588491410:
        return False, f"47# mismatch: {W}", None

    # Verify exact minimum shift/tail bounds across all pairs (x, y) in X^2
    min_y_minus_3x = min(y - 3 * x for x in X for y in X)
    min_3y_minus_x = min(3 * y - x for x in X for y in X)
    if min_y_minus_3x != -75 or min_3y_minus_x != -25:
        return False, f"G7 min-margin mismatch: ({min_y_minus_3x}, {min_3y_minus_x})", None

    # Verify pairwise coprimality directly at a concrete test point D = 101*W + 1
    D_test = 101 * W + 1
    moduli = [D_test + W * d for d in sorted(diffs)]
    for i in range(len(moduli)):
        for j in range(i + 1, len(moduli)):
            if math.gcd(moduli[i], moduli[j]) != 1:
                return False, f"pairwise coprimality failed at test D={D_test}", None

    return True, "THEOREM_HYPOTHESES_OK", {
        "W": W,
        "g7_diffs": len(diffs),
        "g7_H_bound": h_bound,
        "c_mult_W": 204,
        "n0_mult_W": 101,
    }


def verify_all(data_dir):
    ok_th, msg_th, th_info = verify_unconditional_theorem()
    if not ok_th:
        return False, msg_th, None

    with open(os.path.join(data_dir, "witnesses.json"), "r", encoding="utf-8") as f:
        data = json.load(f)

    results = []
    for entry in data["witnesses"]:
        ok, info = verify_witness(entry)
        if not ok:
            return False, info, None
        results.append(info)

    by_label = {r["label"]: r for r in results}
    if "MIN_N" not in by_label or "CAP_100000" not in by_label or "BASELINE_N27" not in by_label:
        return False, "missing required witness labels", None

    return True, "ALL_VERIFIED", {
        "witnesses": results,
        "by_label": by_label,
        "theorem": th_info,
    }


def run_self_test(data_dir, planted_only=False):
    with open(os.path.join(data_dir, "witnesses.json"), "r", encoding="utf-8") as f:
        data = json.load(f)

    # Planted fault 1: shift starting point a -> a + 1 on MIN_N (n=401), breaking CRT alignment
    bad1 = json.loads(json.dumps(data["witnesses"][2]))
    bad1["a"] = str(int(bad1["a"]) + 1)
    ok1, msg1 = verify_witness(bad1)
    if ok1:
        print("SELF_TEST_ERROR: shifted-a planted fault was NOT rejected!", file=sys.stderr)
        raise SystemExit(2)

    # Planted fault 2: lengthen window t -> t + 100 on BASELINE_N27 so every k in S gets an extra hit
    bad2 = json.loads(json.dumps(data["witnesses"][0]))
    bad2["t"] = bad2["t"] + 100
    bad2["M_lower_bound"] = bad2["t"] + 2
    ok2, msg2 = verify_witness(bad2)
    if ok2:
        print("SELF_TEST_ERROR: lengthened-window planted fault was NOT rejected!", file=sys.stderr)
        raise SystemExit(2)

    if planted_only:
        print(f"VIOLATION: planted shift fault detected: {msg1}")
        print(f"VIOLATION: planted window-length fault detected: {msg2}")
        raise SystemExit(VIOLATION_EXIT)

    ok_ctrl, msg_ctrl, _ = verify_all(data_dir)
    if not ok_ctrl:
        print(f"SELF_TEST_ERROR: positive control failed: {msg_ctrl}", file=sys.stderr)
        raise SystemExit(2)

    print(f"VIOLATION: [expected planted-fault catch 1] {msg1}")
    print(f"VIOLATION: [expected planted-fault catch 2] {msg2}")
    print("CONTROL_OK: all 10 Hall-deficient windows and theorem hypotheses verified cleanly.")
    return 0


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def build_constants(base_dir, summary):
    script_path = os.path.abspath(__file__)
    script_hash = sha256_file(script_path)
    data_hash = sha256_file(os.path.join(base_dir, "data", "witnesses.json"))
    m = summary["by_label"]
    th = summary["theorem"]

    return {
        "problem_number": 711,
        "witness_count": len(summary["witnesses"]),
        "baseline_n27_M": m["BASELINE_N27"]["M_lb"],
        "ext_n39_M": m["EXT_3DIV_N39"]["M_lb"],
        "min_beat_n": m["MIN_N"]["n"],
        "min_beat_M": m["MIN_N"]["M_lb"],
        "min_beat_gain": m["MIN_N"]["gain_over_3n_17"],
        "min_beat_ratio_5dp": f"{m['MIN_N']['ratio']:.5f}",
        "cap_500_n": m["CAP_500"]["n"],
        "cap_500_M": m["CAP_500"]["M_lb"],
        "cap_1000_n": m["CAP_1000"]["n"],
        "cap_1000_M": m["CAP_1000"]["M_lb"],
        "cap_1000_ratio_5dp": f"{m['CAP_1000']['ratio']:.5f}",
        "cap_2000_n": m["CAP_2000"]["n"],
        "cap_2000_M": m["CAP_2000"]["M_lb"],
        "cap_5000_n": m["CAP_5000"]["n"],
        "cap_5000_M": m["CAP_5000"]["M_lb"],
        "cap_10000_n": m["CAP_10000"]["n"],
        "cap_10000_M": m["CAP_10000"]["M_lb"],
        "cap_10000_gain": m["CAP_10000"]["gain_over_3n_17"],
        "cap_50000_n": m["CAP_50000"]["n"],
        "cap_50000_M": m["CAP_50000"]["M_lb"],
        "cap_100000_n": m["CAP_100000"]["n"],
        "cap_100000_M": m["CAP_100000"]["M_lb"],
        "cap_100000_gain": m["CAP_100000"]["gain_over_3n_17"],
        "cap_100000_ratio_5dp": f"{m['CAP_100000']['ratio']:.5f}",
        "cap_100000_4n_gap": 4 * m["CAP_100000"]["n"] - m["CAP_100000"]["M_lb"],
        "primorial_47": th["W"],
        "theorem_c_mult": th["c_mult_W"],
        "theorem_n0_mult": th["n0_mult_W"],
        "g7_diffs": th["g7_diffs"],
        "g7_H_bound": th["g7_H_bound"],
        "witnesses_sha256_short": data_hash[:16],
        "verify_sha256_short": script_hash[:16],
        "script_sha256": script_hash,
    }


def main():
    parser = argparse.ArgumentParser(description="Verify Erdős #711 Golomb-ruler Hall obstructions.")
    parser.add_argument("--data-dir", default=None, help="Path to data directory (default: ./data)")
    parser.add_argument("--self-test", action="store_true", help="Run planted-fault negative controls + positive control")
    parser.add_argument("--planted-fault", action="store_true", help="Run planted-fault negative control and exit 10")
    parser.add_argument("--write-constants", action="store_true", help="Write constants.json alongside verify.py")
    args = parser.parse_args()

    base_dir = os.path.dirname(os.path.abspath(__file__))
    data_dir = args.data_dir or os.path.join(base_dir, "data")

    if args.planted_fault:
        run_self_test(data_dir, planted_only=True)
    if args.self_test:
        raise SystemExit(run_self_test(data_dir, planted_only=False))

    ok, msg, summary = verify_all(data_dir)
    if not ok:
        print(f"VIOLATION: {msg}", file=sys.stderr)
        raise SystemExit(VIOLATION_EXIT)

    print("=== Erdős #711 Deterministic Exact Verification ===")
    print("Unconditional G7 + 47# theorem hypotheses verified: |X-X|=43 > 42=2|X|+|X+X|, W=47#=614889782588491410.")
    print(f"Verified {len(summary['witnesses'])} explicit Hall-deficient windows:")
    for r in summary["witnesses"]:
        bm_str = f"  full_matching={r['bipartite_matching']}<{r['n']}" if r["bipartite_matching"] is not None else ""
        print(
            f"  {r['label']:13s} n={r['n']:6d} t={r['t']:6d} => M(n)>={r['M_lb']:6d} "
            f"(ratio={r['ratio']:.5f}, vs 3n-17={r['gain_over_3n_17']:+7d}) "
            f"|S|={r['S_size']:2d}>|H|={r['H_size']:2d}{bm_str}"
        )
    print("VERDICT: ALL_CHECKS_PASSED")

    if args.write_constants:
        consts = build_constants(base_dir, summary)
        with open(os.path.join(base_dir, "constants.json"), "w", encoding="utf-8") as f:
            json.dump(consts, f, indent=2, sort_keys=True)
            f.write("\n")
        print("Wrote constants.json.")


if __name__ == "__main__":
    main()
