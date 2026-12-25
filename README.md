# Erdős Problem #711 — Breaking the $3n - 17$ Barrier via Golomb-Ruler 3-Cluster Hall Obstructions ($M(401) \ge 1253$ to $M(99943) \ge 399429$ and Unconditional $M(n) \ge 4n - C$)

This repository gives an elementary additive-combinatorics construction (3-cluster Golomb-ruler Hall obstructions) together with <!-- const:witness_count -->10<!-- /const --> independently dual-verified explicit CRT witnesses for **Erdős Problem #711** ([erdosproblems.com/711](https://www.erdosproblems.com/711), [erdosproblemaday.com/problem/711](https://erdosproblemaday.com/problem/711)).

> **Scope note.** Erdős Problem #711 Part 1 asks whether $M(n) = \max_m f(n, m) \le n^{1+o(1)}$, which remains **open** (and Part 2 was resolved by van Doorn, 2026). All results here are explicit finite lower-bound witnesses and an elementary unconditional $4n - C$ lower bound; nothing here resolves Part 1.

## Problem Definition

For integers $n \ge 1$ and $m \ge 0$, let $f(n, m)$ be the least integer $L$ such that the open interval $(m, m + L)$ contains $n$ distinct integers $a_1, \dots, a_n$ with $k \mid a_k$ for all $1 \le k \le n$, and let $M(n) = \max_{m \ge 0} f(n, m)$. An open interval $(m, m + L)$ contains $t = L - 1$ consecutive integers $\{a, a+1, \dots, a+t-1\}$ ($a = m + 1$). If a subset $S \subseteq \{1, \dots, n\}$ has multiples inside $\{a, \dots, a+t-1\}$ at strictly fewer than $|S|$ positions ($|H| < |S|$), Hall's Marriage Theorem implies no matching exists, proving $M(n) \ge f(n, a-1) \ge t + 2$.

## Prior Finite Frontier (December 2026)

- `itsfinidi` ([z8dwud](https://erdosproblemaday.com/submission/z8dwud), Dec 21, 2026): exact $M(1..26)$ matching $\max(2n-1, 3n-17-3\cdot\mathbf{1}[3\mid n])$ for $2 \le n \le 26$, plus the explicit 2-cluster CRT lower bound $M(n) \ge 3n - 17$ ($3 \nmid n$), $3n - 20$ ($3 \mid n$) for $n \ge 11$.
- David Balsa (`davidbp87-droid/erdos-711-m27-lower-bound`, Dec 25, 2026): explicit 7-modulus deficient window proving $M(27) \ge 64 = 3(27) - 17$, exceeding the $3\mid n$ formula $61$ by $3$.
- Asymptotic superlinear lower bounds exist in the literature (Erdős–Pomerance 1980, Chen–Korsky 2026), but no explicit finite Hall-deficient windows breaking the $3n - 17$ linear construction barrier were tabulated.

## Main Results

### 1. Elementary Golomb-Ruler 3-Cluster Theorem ($M(n) \ge 4n - C$)

Let $X \subset \{0, 1, \dots, L\}$ be any finite set satisfying $|X - X| > 2|X| + |X + X|$ (which holds for every Golomb ruler of size $|X| \ge 7$, since $|X - X| = |X|(|X|-1) + 1$ while $|X + X| = \binom{|X|+1}{2}$). Given a center $D$ and wheel $W \ge 1$, form three hit clusters
$$A = \{x_0 + 2Wx : x \in X\}, \quad B = \{x_0 + D + W(x+y) : x, y \in X\}, \quad C = \{x_0 + 2D + 2Wy : y \in X\},$$
of combined size $|H| = |A \cup B \cup C| \le 2|X| + |X + X|$. For every difference $d = y - x \in X - X$, the modulus $k = D + W d$ aligned to $a + x_0 + 2Wx \equiv 0 \pmod k$ hits only inside $H$ at $x_0 + 2Wx \in A$, $x_0 + D + W(x+y) \in B$, and $x_0 + 2D + 2Wy \in C$, with previous multiple $< 0$ and fourth multiple $\ge t$ whenever $x_0 < \min(k - 2Wx)$ and $t \le \min(x_0 + 2Wx + 3k)$.

**Unconditional Corollary.** Take the optimal $7$-element Golomb ruler $X = \{0, 1, 4, 10, 18, 23, 25\}$ ($L = 25$, $|X - X| =$ <!-- const:g7_diffs -->43<!-- /const --> $>$ <!-- const:g7_H_bound -->42<!-- /const --> $= 2|X| + |X + X|$) and the primorial wheel $W = 47\# =$ <!-- const:primorial_47 -->614889782588491410<!-- /const -->. For every $D \equiv 1 \pmod W$, any prime $p$ dividing two distinct moduli $k_i = D + W d_i$ satisfies $p \nmid W$ (so $p > 50$) yet $p \mid (d_1 - d_2)$ with $0 < |d_1 - d_2| \le 50$, impossible. Hence all $43$ moduli are **pairwise coprime**, so CRT always admits a solution $a \ge 1$. With $x_0 = D - 75W - 1$, $t = 4D - 100W - 1$, and choosing the largest $D \equiv 1 \pmod W$ with $D + 25W \le n$:
$$M(n) \ge 4n - <!-- const:theorem_c_mult -->204<!-- /const --> \cdot 47\# + 5 \qquad \text{for all } n \ge <!-- const:theorem_n0_mult -->101<!-- /const --> \cdot 47\# + 1.$$

### 2. Explicit Dual-Verified Deficient Windows Breaking $3n - 17$ (Down to $n = $ <!-- const:min_beat_n -->401<!-- /const --> and Up to Ratio <!-- const:cap_100000_ratio_5dp -->3.99657<!-- /const -->)

By taking $W = 1$ with optimal Golomb rulers ($r \in \{7, 8, 9, 10\}$) and selecting a maximum CRT-compatible subset $S \subseteq D + (X - X)$ with $|S| > |H_{\text{used}}|$, we obtain concrete small-$n$ Hall-deficient windows (`data/witnesses.json`, 6.4 KB) shattering $3n - 17$ starting at $n =$ <!-- const:min_beat_n -->401<!-- /const --> and approaching $4n - 343$ by $n =$ <!-- const:cap_100000_n -->99943<!-- /const -->:

| Label | $n$ | Window $t$ | Proved $M(n) \ge$ | $M(n)/n$ | Gain vs $3n - 17$ | Hall $|S| > |H|$ |
|---|---:|---:|---:|---:|---:|---:|
| `BASELINE_N27` (matches `davidbp87-droid`) | $27$ | $62$ | <!-- const:baseline_n27_M -->64<!-- /const --> | $2.37037$ | $+0$ ($+3$ vs $3n-20$) | $7 > 6$ |
| `EXT_3DIV_N39` ($3\mid n$ extension) | $39$ | $98$ | <!-- const:ext_n39_M -->100<!-- /const --> | $2.56410$ | $+0$ ($+3$ vs $3n-20$) | $7 > 6$ |
| `MIN_N` (**first break of $3n - 17$**) | <!-- const:min_beat_n -->401<!-- /const --> | $1251$ | **<!-- const:min_beat_M -->1253<!-- /const -->** | <!-- const:min_beat_ratio_5dp -->3.12469<!-- /const --> | **$+<!-- const:min_beat_gain -->67<!-- /const -->$** | $47 > 46$ |
| `CAP_500` | <!-- const:cap_500_n -->463<!-- /const --> | $1507$ | **<!-- const:cap_500_M -->1509<!-- /const -->** | $3.25918$ | $+137$ | $45 > 44$ |
| `CAP_1000` | <!-- const:cap_1000_n -->984<!-- /const --> | $3620$ | **<!-- const:cap_1000_M -->3622<!-- /const -->** | <!-- const:cap_1000_ratio_5dp -->3.68089<!-- /const --> | $+687$ | $43 > 42$ |
| `CAP_2000` | <!-- const:cap_2000_n -->1991<!-- /const --> | $7406$ | **<!-- const:cap_2000_M -->7408<!-- /const -->** | $3.72074$ | $+1452$ | $58 > 57$ |
| `CAP_5000` | <!-- const:cap_5000_n -->4978<!-- /const --> | $19567$ | **<!-- const:cap_5000_M -->19569<!-- /const -->** | $3.93110$ | $+4652$ | $45 > 44$ |
| `CAP_10000` | <!-- const:cap_10000_n -->9985<!-- /const --> | $39337$ | **<!-- const:cap_10000_M -->39339<!-- /const -->** | $3.93981$ | **$+<!-- const:cap_10000_gain -->9401<!-- /const -->$** | $66 > 65$ |
| `CAP_50000` | <!-- const:cap_50000_n -->49949<!-- /const --> | $199383$ | **<!-- const:cap_50000_M -->199385<!-- /const -->** | $3.99177$ | $+49555$ | $51 > 50$ |
| `CAP_100000` ($4n - M =$ <!-- const:cap_100000_4n_gap -->343<!-- /const -->) | <!-- const:cap_100000_n -->99943<!-- /const --> | $399427$ | **<!-- const:cap_100000_M -->399429<!-- /const -->** | **<!-- const:cap_100000_ratio_5dp -->3.99657<!-- /const -->** | **$+<!-- const:cap_100000_gain -->99617<!-- /const -->$** | $46 > 45$ |

## Repository Contents & Dual Verification

- `data/witnesses.json` (SHA-256 prefix `<!-- const:witnesses_sha256_short -->1548f9e74416a59b<!-- /const -->`): All 10 explicit CRT starting integers `a`, Hall sets `S`, and hit-position sets `H`.
- `verify.py` (SHA-256 prefix `<!-- const:verify_sha256_short -->40832f08757f7fcf<!-- /const -->`): Stdlib-only Python 3.9+ exact arbitrary-precision verifier (divisibility, Hall deficiency, independent bipartite matching on $n \in \{27, 39\}$, algebraic verification of the $47\#$ theorem, and `--self-test` / `--planted-fault`).
- `verify_independent.cpp`: Zero-dependency C++17 verifier performing exact arbitrary-precision decimal modular reduction (`a mod k`) from scratch.

```sh
python3 verify.py
python3 verify.py --self-test
python3 verify.py --planted-fault   # exits 10 with VIOLATION:

g++ -O3 -std=c++17 verify_independent.cpp -o verify_independent
./verify_independent data
```

## Credits & Disclosure

- Prior work credits: Erdős & Pomerance (1980), van Doorn (2026), Kominers (2026), Chen & Korsky (2026), `itsfinidi` (`z8dwud`), `jesus` (`n39ps7`), Tony Montero Canete (`vktcqp`), and David Balsa (`davidbp87-droid/erdos-711-m27-lower-bound`).
- Construction discovery and packaging were assisted by AI agents; all bounds rest solely on the self-contained algebraic proof and deterministic exact verification of the 10 CRT witnesses in `data/witnesses.json`.
