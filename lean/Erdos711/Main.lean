import Erdos711.Core
import Erdos711.GeneralCluster
import Erdos711.Cert4
import Erdos711.Cert17_4
import Erdos711.Cert9_2

/-!
# Erdős Problem #711 — Main Theorem Suite (v0.2.0)

Exports all five verified partial theorems for Erdős Problem #711 (open Part 1;
Part 2 was solved asymptotically by van Doorn 2026, `M(n) ≫ n log n / log log n`):

1. `four_hits_of_ge_four_mul_succ` (3-hit impossibility barrier): whenever `L ≥ 4(n + 1)`,
   every modulus `1 ≤ k ≤ n` has at least 4 distinct multiples strictly inside `(m, m + L)`,
   proving no 3-hit obstruction can reach `4(n + 1)`.
2. `erdos_711_four_linear`: for every `n ≥ 26500`, there exist `m > 0` and `L ≥ 4(n + 1)`
   with `¬ HasDivisibleDistinctTuple n m L` (first explicit universal `4(n + 1)` threshold,
   breaking the `4n` ceiling of 3-hit constructions).
3. `erdos_711_seventeen_quarters`: for every `n ≥ 49000`, there exist `m > 0` and `L` with
   `17(n + 1) ≤ 4L` and `¬ HasDivisibleDistinctTuple n m L`.
4. `erdos_711_nine_halves`: for every `n ≥ 74000`, there exist `m > 0` and `L` with
   `9(n + 1) ≤ 2L` and `¬ HasDivisibleDistinctTuple n m L`.
5. `erdos_711_arbitrary_linear`: for every `r ≥ 2`, there exists `N` such that for every
   `n ≥ N`, there exist `m > 0` and `L ≥ r(n + 1)` with `¬ HasDivisibleDistinctTuple n m L`
   (purely combinatorial `r`-cluster base-`(r + 1)` + factorial-wheel generalization).
-/

namespace Erdos711

/-- Combined summary theorem packaging all three explicit 4-cluster finite-threshold tiers. -/
theorem erdos_711_explicit_ladder :
    (∀ n, 26500 ≤ n →
      ∃ m L : ℕ, 0 < m ∧ 4 * (n + 1) ≤ L ∧ ¬ HasDivisibleDistinctTuple n m L) ∧
    (∀ n, 49000 ≤ n →
      ∃ m L : ℕ, 0 < m ∧ 17 * (n + 1) ≤ 4 * L ∧ ¬ HasDivisibleDistinctTuple n m L) ∧
    (∀ n, 74000 ≤ n →
      ∃ m L : ℕ, 0 < m ∧ 9 * (n + 1) ≤ 2 * L ∧ ¬ HasDivisibleDistinctTuple n m L) := by
  refine ⟨?_, erdos_711_seventeen_quarters, erdos_711_nine_halves⟩
  intro n hn
  rcases erdos_711_four_linear n hn with ⟨m, L, hm, hL, hfail⟩
  exact ⟨m, L, hm, by omega, hfail⟩

/-- Minimal-interval-length consequence: for every `n ≥ 26500`, there exists `m > 0` such that
every `L` with `IsMinimalIntervalLength n m L` satisfies `4 * (n + 1) < L` (hence `4n + 5 ≤ L`). -/
theorem erdos_711_minimal_four_linear :
    ∀ n, 26500 ≤ n →
      ∃ m : ℕ, 0 < m ∧ ∀ L : ℕ, IsMinimalIntervalLength n m L → 4 * (n + 1) < L := by
  intro n hn
  rcases erdos_711_four_linear n hn with ⟨m, L₀, hm, hL₀, hfail⟩
  refine ⟨m, hm, fun L hmin => ?_⟩
  have hlt := lt_of_not_hasTuple_of_minimal hfail hmin
  omega

end Erdos711
