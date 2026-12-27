# Erdős #711 · Three explicit thresholds for distinct multiples

For every integer $n$ in each range below, the worst-case minimum interval length $M(n)$ satisfies the indicated **strict** lower bound. The Lean 4 proofs cover every $n$ from the threshold onward.

| Result | Range | Bound | Lean declaration in `Erdos711` |
|---|---:|---|---|
| T2 | $n ≥ 26500$ | $M(n) > 4(n+1)$ | `erdos_711_four_linear` |
| T3 | $n ≥ 49000$ | $M(n) > 17(n+1)/4$ | `erdos_711_seventeen_quarters` |
| T4 | $n ≥ 74000$ | $M(n) > 9(n+1)/2$ | `erdos_711_nine_halves` |

**Partial result · v0.2.0.** [Iban Ameztoy (7z48yu)](https://erdosproblemaday.com/submission/7z48yu) gives slope $15/4$ starting at $463$. The higher slopes above start later. We make no claim of optimality, priority, or improvement at the earlier slopes. Stronger asymptotic bounds are known.

## 1. Statement and scope

Let $f(n,m)$ be the least integer $L$ for which the **open** interval $(m,m+L)$ contains distinct integers $a_1,\dots,a_n$ with $k\mid a_k$ for every $1\le k\le n$. Write $M(n)=\max_{m\ge0}f(n,m)$.

[Main.lean](lean/Erdos711/Main.lean) combines the three results in `erdos_711_explicit_ladder`. For example, the last conjunct is

```lean
∀ n, 74000 ≤ n →
  ∃ m L : ℕ, 0 < m ∧ 9 * (n + 1) ≤ 2 * L ∧ ¬ HasDivisibleDistinctTuple n m L
```

An assignment at any shorter length would still work at $L$. Thus the failure at $L$ implies $M(n)\ge f(n,m)>L$, which explains the strict inequalities in the table.

**Statement fidelity.** The bodies of `HasDivisibleDistinctTuple` and `IsMinimalIntervalLength` match the text of [Formal Conjectures 711.lean at 7db2ea3b](https://github.com/google-deepmind/formal-conjectures/blob/7db2ea3b91bfbd0ab620215163e6c488bbb916d5/FormalConjectures/ErdosProblems/711.lean) after normalizing `Nat` and `ℕ`. [UpstreamCheck.lean](lean/Erdos711/UpstreamCheck.lean) proves equality by `rfl` between two copies in this repository. Formal Conjectures has no corresponding lower-bound theorem, so there is no kernel bridge to an upstream theorem.

**What is not claimed.** These lower bounds do not decide the proposed upper bound $M(n)\le n^{1+o(1)}$ in [problem #711](https://www.erdosproblems.com/711). They give no asymptotic improvement.

## 2. Why a finite check suffices

The first four multiples of $k$ after $m$ lie at most $4k$ above $m$. For $1\le k\le n$ and $L\ge4(n+1)$ all four lie inside the interval. This elementary observation (T1) explains why constructions that allow only three hits per modulus stop short.

Each certificate row chooses moduli $k=D+d$ and a common start $m$ by compatible congruences. In the interval of length $5D$, their hits have offsets $D-x(d)+q(D+d)$ for $q=0,1,2,3$. Writing $d=a_0+12a_1+72a_2+864a_3$ and $x(d)=12a_1+216a_2+1728a_3$ makes one digit cancel for each $q$. Many moduli therefore share positions. [MixedRadix4.lean](lean/Erdos711/MixedRadix4.lean) bounds the union of those positions. Since the union is smaller than the set of moduli, an injective assignment is impossible.

The <!-- const:total_rows -->63<!-- /const --> rows in [rows.json](data/rows.json) cover the following base ranges. Each row handles a whole interval of $n$ by keeping the same obstruction while adding required moduli.

See the [certificate table](certificates.md) for per-tier counts, coverage and hit bounds.

For $N\ge2n$, a matching in $(2m,2m+2L)$ for the first $N$ moduli would give one in $(m,m+L)$ by taking the even indices and halving their assigned values. Starting with $n=\lfloor N/2\rfloor$ preserves the slope because $N+1\le2(n+1)$. Induction from $[N_0,2N_0-1]$ now covers every larger integer. See [Core.lean](lean/Erdos711/Core.lean).

## 3. How to verify

From the repository root with Python 3.9+, Git and [Elan](https://github.com/leanprover/elan) on PATH, run `./verify.sh`. It checks the Python certificates and controls, fetches the Mathlib cache and builds the pinned Lean 4.37.0 project. The first build needs internet access.

To run the checks separately from the root, use

```sh
python3 verify.py
python3 verify.py --self-test
(cd lean && lake exe cache get && lake build)
```

The self-test ends with `CONTROL_OK`. A separate negative control, `python3 verify.py --planted-fault`, deliberately exits 10 with `VIOLATION:`. Python checks finite witnesses. Lean also proves the extension to all larger integers.

The [pre-release audit](lean_gate_receipt.txt) records kernel replay and an axiom check limited to `propext`, `Classical.choice` and `Quot.sound`. The [mutation receipt](mutation_check_receipt.txt) records two tests. Changing 26500 to 26499 left an uncovered case and `omega` failed. Substituting `sorry` triggered the source scan and the `sorryAx` audit. Restoring the proof passed.

## 4. Prior work and credits (2026-12-27)

[Erdős–Pomerance (1980)](https://math.dartmouth.edu/~carlp/PDF/matching.pdf) already give a superlinear lower bound for $f(n,n)$ of order at least $n\sqrt{\log n/\log\log n}$. [Van Doorn](https://math.colgate.edu/~integers/aa7/aa7.pdf) resolved the second question with $M(n)-f(n,n)\gg n\log n/\log\log n$. See also [Kominers](https://arxiv.org/abs/2607.10431) and [Chen–Korsky](https://arxiv.org/abs/2607.26450) for stronger growth estimates. These results imply the eventual bound for every fixed integer slope in [GeneralCluster.lean](lean/Erdos711/GeneralCluster.lean) (T5), included as an elementary construction.

The [EPAD board](https://erdosproblemaday.com/problem/711) includes itsfinidi [z8dwud](https://erdosproblemaday.com/submission/z8dwud), jesus [n39ps7](https://erdosproblemaday.com/submission/n39ps7), Tony Montero Canete [vktcqp](https://erdosproblemaday.com/submission/vktcqp), Juan Beltran [nk2wbu](https://erdosproblemaday.com/submission/nk2wbu), David Balsa [vg1v6c](https://erdosproblemaday.com/submission/vg1v6c), thealex9817 [qdene6](https://erdosproblemaday.com/submission/qdene6), our earlier witnesses [t3xuf5](https://erdosproblemaday.com/submission/t3xuf5), Ameztoy's thresholds above and Ignacio Rosales's exceptional-set bounds [jzso1a](https://erdosproblemaday.com/submission/jzso1a).

**AI involvement.** Under human direction, Gemini developed the construction, Lean proofs and Python verifier. Claude independently reviewed the proofs and reran checks. Codex prepared the release. No human peer review is claimed.

**License.** [Apache-2.0](LICENSE) applies to v0.2.0. See the [upstream notice](lean/NOTICE). The earlier witnesses, Python and C++17 verifiers and their original instructions are preserved in [legacy/](legacy/) under their [MIT license](legacy/LICENSE).
