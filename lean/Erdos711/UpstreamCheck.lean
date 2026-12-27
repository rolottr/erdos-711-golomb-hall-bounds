import Upstream.Erdos711
import Erdos711.Main

/-!
# Upstream Statement Fidelity Bridge for Erdős Problem #711

Proves definitional agreement (`rfl`) between our definitions in `Erdos711` and the
verbatim definitions vendored from `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/711.lean`, commit `7db2ea3b91bfbd0ab620215163e6c488bbb916d5`),
and restates the main partial theorems directly in terms of
`Upstream.Erdos711.HasDivisibleDistinctTuple` and `Upstream.Erdos711.IsMinimalIntervalLength`.

Includes concrete non-vacuity witnesses (`witness_hasTuple_small`, `witness_minimal_n1`).
-/

namespace Erdos711.UpstreamCheck

theorem hasTuple_defs_agree :
    @Erdos711.HasDivisibleDistinctTuple = @Upstream.Erdos711.HasDivisibleDistinctTuple := rfl

theorem isMinimal_defs_agree :
    @Erdos711.IsMinimalIntervalLength = @Upstream.Erdos711.IsMinimalIntervalLength := rfl

/-- Non-vacuity witness: `HasDivisibleDistinctTuple 2 0 3` holds via `(1, 2) ∈ (0, 3)`. -/
theorem witness_hasTuple_small : Upstream.Erdos711.HasDivisibleDistinctTuple 2 0 3 := by
  refine ⟨fun i => i.val + 1, ?_, ?_⟩
  · intro i j h
    dsimp only at h
    exact Fin.ext (by omega)
  · intro i
    dsimp only
    exact ⟨by omega, by omega, dvd_refl _⟩

/-- Non-vacuity witness: `IsMinimalIntervalLength 1 0 2` holds (`(0, 2) = {1}`). -/
theorem witness_minimal_n1 : Upstream.Erdos711.IsMinimalIntervalLength 1 0 2 := by
  refine ⟨⟨fun _ => 1, fun i j _ => Subsingleton.elim i j, fun i => ?_⟩, ?_⟩
  · dsimp only
    have hi : i.val = 0 := by omega
    rw [hi]
    exact ⟨by omega, by omega, dvd_refl 1⟩
  · intro L' ⟨a, _, hp⟩
    rcases hp ⟨0, by omega⟩ with ⟨h1, h2, _⟩
    omega

/-- Upstream-stated universal explicit ladder (`4(n+1)`, `17(n+1)/4`, `9(n+1)/2`). -/
theorem upstream_explicit_ladder :
    (∀ n, 26500 ≤ n →
      ∃ m L : ℕ, 0 < m ∧ 4 * (n + 1) ≤ L ∧ ¬ Upstream.Erdos711.HasDivisibleDistinctTuple n m L) ∧
    (∀ n, 49000 ≤ n →
      ∃ m L : ℕ, 0 < m ∧ 17 * (n + 1) ≤ 4 * L ∧ ¬ Upstream.Erdos711.HasDivisibleDistinctTuple n m L) ∧
    (∀ n, 74000 ≤ n →
      ∃ m L : ℕ, 0 < m ∧ 9 * (n + 1) ≤ 2 * L ∧ ¬ Upstream.Erdos711.HasDivisibleDistinctTuple n m L) :=
  Erdos711.erdos_711_explicit_ladder

/-- Upstream-stated minimal-interval-length bound (`L > 4(n+1)` for all `n ≥ 26500`). -/
theorem upstream_minimal_four_linear :
    ∀ n, 26500 ≤ n →
      ∃ m : ℕ, 0 < m ∧ ∀ L : ℕ, Upstream.Erdos711.IsMinimalIntervalLength n m L → 4 * (n + 1) < L :=
  Erdos711.erdos_711_minimal_four_linear

/-- Upstream-stated general arbitrary-slope `r`-cluster theorem. -/
theorem upstream_arbitrary_linear (r : ℕ) (hr : 2 ≤ r) :
    ∃ N : ℕ, ∀ n, N ≤ n →
      ∃ m L : ℕ, 0 < m ∧ r * (n + 1) ≤ L ∧ ¬ Upstream.Erdos711.HasDivisibleDistinctTuple n m L :=
  Erdos711.erdos_711_arbitrary_linear r hr

end Erdos711.UpstreamCheck
