import Erdos711.Cert17_4A
import Erdos711.Cert17_4B

namespace Erdos711

theorem erdos_711_seventeen_quarters : ∀ n, 49000 ≤ n →
    ∃ m L : ℕ, 0 < m ∧ 17 * (n + 1) ≤ 4 * L ∧ ¬ HasDivisibleDistinctTuple n m L := by
  apply extend_linear_bound (c := 17) (d := 4) (N₀ := 49000) (by omega)
  intro n hn1 hn2
  by_cases h0 : n ≤ 49515
  · rcases Cert17_4A.row_0 with ⟨m, hm, hfail⟩
    exact ⟨m, 210445, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h1 : n ≤ 50122
  · rcases Cert17_4A.row_1 with ⟨m, hm, hfail⟩
    exact ⟨m, 213025, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h2 : n ≤ 50836
  · rcases Cert17_4A.row_2 with ⟨m, hm, hfail⟩
    exact ⟨m, 216060, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h3 : n ≤ 51676
  · rcases Cert17_4A.row_3 with ⟨m, hm, hfail⟩
    exact ⟨m, 219630, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h4 : n ≤ 52664
  · rcases Cert17_4A.row_4 with ⟨m, hm, hfail⟩
    exact ⟨m, 223830, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h5 : n ≤ 53827
  · rcases Cert17_4A.row_5 with ⟨m, hm, hfail⟩
    exact ⟨m, 228770, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h6 : n ≤ 55195
  · rcases Cert17_4A.row_6 with ⟨m, hm, hfail⟩
    exact ⟨m, 234585, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h7 : n ≤ 56804
  · rcases Cert17_4A.row_7 with ⟨m, hm, hfail⟩
    exact ⟨m, 241425, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h8 : n ≤ 58697
  · rcases Cert17_4A.row_8 with ⟨m, hm, hfail⟩
    exact ⟨m, 249470, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h9 : n ≤ 60924
  · rcases Cert17_4B.row_9 with ⟨m, hm, hfail⟩
    exact ⟨m, 258935, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h10 : n ≤ 63544
  · rcases Cert17_4B.row_10 with ⟨m, hm, hfail⟩
    exact ⟨m, 270070, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h11 : n ≤ 66627
  · rcases Cert17_4B.row_11 with ⟨m, hm, hfail⟩
    exact ⟨m, 283170, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h12 : n ≤ 70254
  · rcases Cert17_4B.row_12 with ⟨m, hm, hfail⟩
    exact ⟨m, 298585, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h13 : n ≤ 74521
  · rcases Cert17_4B.row_13 with ⟨m, hm, hfail⟩
    exact ⟨m, 316720, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h14 : n ≤ 79541
  · rcases Cert17_4B.row_14 with ⟨m, hm, hfail⟩
    exact ⟨m, 338055, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h15 : n ≤ 85447
  · rcases Cert17_4B.row_15 with ⟨m, hm, hfail⟩
    exact ⟨m, 363155, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h16 : n ≤ 92395
  · rcases Cert17_4B.row_16 with ⟨m, hm, hfail⟩
    exact ⟨m, 392685, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  · rcases Cert17_4B.row_17 with ⟨m, hm, hfail⟩
    exact ⟨m, 427425, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩

end Erdos711
