import Erdos711.Cert9_2A
import Erdos711.Cert9_2B
import Erdos711.Cert9_2C

namespace Erdos711

theorem erdos_711_nine_halves : ∀ n, 74000 ≤ n →
    ∃ m L : ℕ, 0 < m ∧ 9 * (n + 1) ≤ 2 * L ∧ ¬ HasDivisibleDistinctTuple n m L := by
  apply extend_linear_bound (c := 9) (d := 2) (N₀ := 74000) (by omega)
  intro n hn1 hn2
  by_cases h0 : n ≤ 74542
  · rcases Cert9_2A.row_0 with ⟨m, hm, hfail⟩
    exact ⟨m, 335445, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h1 : n ≤ 75145
  · rcases Cert9_2A.row_1 with ⟨m, hm, hfail⟩
    exact ⟨m, 338160, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h2 : n ≤ 75815
  · rcases Cert9_2A.row_2 with ⟨m, hm, hfail⟩
    exact ⟨m, 341175, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h3 : n ≤ 76560
  · rcases Cert9_2A.row_3 with ⟨m, hm, hfail⟩
    exact ⟨m, 344525, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h4 : n ≤ 77387
  · rcases Cert9_2A.row_4 with ⟨m, hm, hfail⟩
    exact ⟨m, 348250, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h5 : n ≤ 78306
  · rcases Cert9_2A.row_5 with ⟨m, hm, hfail⟩
    exact ⟨m, 352385, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h6 : n ≤ 79327
  · rcases Cert9_2A.row_6 with ⟨m, hm, hfail⟩
    exact ⟨m, 356980, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h7 : n ≤ 80462
  · rcases Cert9_2A.row_7 with ⟨m, hm, hfail⟩
    exact ⟨m, 362085, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h8 : n ≤ 81723
  · rcases Cert9_2A.row_8 with ⟨m, hm, hfail⟩
    exact ⟨m, 367760, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h9 : n ≤ 83124
  · rcases Cert9_2B.row_9 with ⟨m, hm, hfail⟩
    exact ⟨m, 374065, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h10 : n ≤ 84681
  · rcases Cert9_2B.row_10 with ⟨m, hm, hfail⟩
    exact ⟨m, 381070, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h11 : n ≤ 86411
  · rcases Cert9_2B.row_11 with ⟨m, hm, hfail⟩
    exact ⟨m, 388855, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h12 : n ≤ 88333
  · rcases Cert9_2B.row_12 with ⟨m, hm, hfail⟩
    exact ⟨m, 397505, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h13 : n ≤ 90469
  · rcases Cert9_2B.row_13 with ⟨m, hm, hfail⟩
    exact ⟨m, 407115, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h14 : n ≤ 92842
  · rcases Cert9_2B.row_14 with ⟨m, hm, hfail⟩
    exact ⟨m, 417795, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h15 : n ≤ 95479
  · rcases Cert9_2B.row_15 with ⟨m, hm, hfail⟩
    exact ⟨m, 429660, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h16 : n ≤ 98409
  · rcases Cert9_2B.row_16 with ⟨m, hm, hfail⟩
    exact ⟨m, 442845, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h17 : n ≤ 101664
  · rcases Cert9_2B.row_17 with ⟨m, hm, hfail⟩
    exact ⟨m, 457495, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h18 : n ≤ 105281
  · rcases Cert9_2C.row_18 with ⟨m, hm, hfail⟩
    exact ⟨m, 473770, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h19 : n ≤ 109300
  · rcases Cert9_2C.row_19 with ⟨m, hm, hfail⟩
    exact ⟨m, 491855, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h20 : n ≤ 113765
  · rcases Cert9_2C.row_20 with ⟨m, hm, hfail⟩
    exact ⟨m, 511950, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h21 : n ≤ 118726
  · rcases Cert9_2C.row_21 with ⟨m, hm, hfail⟩
    exact ⟨m, 534275, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h22 : n ≤ 124239
  · rcases Cert9_2C.row_22 with ⟨m, hm, hfail⟩
    exact ⟨m, 559080, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h23 : n ≤ 130364
  · rcases Cert9_2C.row_23 with ⟨m, hm, hfail⟩
    exact ⟨m, 586645, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h24 : n ≤ 137170
  · rcases Cert9_2C.row_24 with ⟨m, hm, hfail⟩
    exact ⟨m, 617270, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  by_cases h25 : n ≤ 144727
  · rcases Cert9_2C.row_25 with ⟨m, hm, hfail⟩
    exact ⟨m, 651280, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩
  · rcases Cert9_2C.row_26 with ⟨m, hm, hfail⟩
    exact ⟨m, 689085, hm, by omega, not_hasTuple_mono_n (by omega) hfail⟩

end Erdos711
