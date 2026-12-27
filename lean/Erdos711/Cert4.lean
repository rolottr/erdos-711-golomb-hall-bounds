import Erdos711.Cert4A
import Erdos711.Cert4B

namespace Erdos711

theorem erdos_711_four_linear : ∀ n, 26500 ≤ n →
    ∃ m L : ℕ, 0 < m ∧ 4 * (n + 1) ≤ 1 * L ∧ ¬ HasDivisibleDistinctTuple n m L := by
  apply extend_linear_bound (c := 4) (d := 1) (N₀ := 26500) (by omega)
  intro n hn1 hn2
  by_cases h0 : n ≤ 26645
  · rcases Cert4A.row_0 with ⟨m, hm, hfail⟩
    exact ⟨m, 106585, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h1 : n ≤ 26827
  · rcases Cert4A.row_1 with ⟨m, hm, hfail⟩
    exact ⟨m, 107315, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h2 : n ≤ 27055
  · rcases Cert4A.row_2 with ⟨m, hm, hfail⟩
    exact ⟨m, 108225, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h3 : n ≤ 27340
  · rcases Cert4A.row_3 with ⟨m, hm, hfail⟩
    exact ⟨m, 109365, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h4 : n ≤ 27696
  · rcases Cert4A.row_4 with ⟨m, hm, hfail⟩
    exact ⟨m, 110790, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h5 : n ≤ 28137
  · rcases Cert4A.row_5 with ⟨m, hm, hfail⟩
    exact ⟨m, 112555, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h6 : n ≤ 28692
  · rcases Cert4A.row_6 with ⟨m, hm, hfail⟩
    exact ⟨m, 114775, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h7 : n ≤ 29386
  · rcases Cert4A.row_7 with ⟨m, hm, hfail⟩
    exact ⟨m, 117550, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h8 : n ≤ 30251
  · rcases Cert4A.row_8 with ⟨m, hm, hfail⟩
    exact ⟨m, 121010, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h9 : n ≤ 31335
  · rcases Cert4B.row_9 with ⟨m, hm, hfail⟩
    exact ⟨m, 125345, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h10 : n ≤ 32690
  · rcases Cert4B.row_10 with ⟨m, hm, hfail⟩
    exact ⟨m, 130765, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h11 : n ≤ 34380
  · rcases Cert4B.row_11 with ⟨m, hm, hfail⟩
    exact ⟨m, 137525, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h12 : n ≤ 36496
  · rcases Cert4B.row_12 with ⟨m, hm, hfail⟩
    exact ⟨m, 145990, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h13 : n ≤ 39141
  · rcases Cert4B.row_13 with ⟨m, hm, hfail⟩
    exact ⟨m, 156570, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h14 : n ≤ 42444
  · rcases Cert4B.row_14 with ⟨m, hm, hfail⟩
    exact ⟨m, 169780, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h15 : n ≤ 46574
  · rcases Cert4B.row_15 with ⟨m, hm, hfail⟩
    exact ⟨m, 186300, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h16 : n ≤ 51730
  · rcases Cert4B.row_16 with ⟨m, hm, hfail⟩
    exact ⟨m, 206925, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  · rcases Cert4B.row_17 with ⟨m, hm, hfail⟩
    exact ⟨m, 232590, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩

end Erdos711
