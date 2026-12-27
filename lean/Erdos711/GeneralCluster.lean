import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Erdos711.Core

/-!
# General Elementary `r`-Cluster Mixed-Radix Hall Obstruction (Arbitrary Slope `r ≥ 2`)

Proves `erdos_711_arbitrary_linear`: for every integer `r ≥ 2`, there is an explicit
threshold `N(r)` such that for every `n ≥ N(r)`, there exist `m > 0` and `L ≥ r * (n + 1)`
with `¬ HasDivisibleDistinctTuple n m L`.

*Literature Note:* Wouter van Doorn (`arXiv:2601.16972`, *Integers* 2026) already proved
the asymptotically stronger superlinear bound `M(n) ≫ n log n / log log n`. This theorem
is a purely elementary combinatorial `r`-cluster generalization of our finite-threshold
4-cluster engine (zero analytic inputs).
-/

namespace Erdos711

open scoped BigOperators

section GeneralCluster

/-- Base-`B` value of a digit vector `a : Fin r → Fin B`. -/
def baseVal {r B : ℕ} (a : Fin r → Fin B) : ℕ :=
  ∑ i : Fin r, (a i : ℕ) * B ^ i.val

/-- Weighted digit shift `x(a) = ∑ i, i * a i * B ^ i`. -/
def weightedShift {r B : ℕ} (a : Fin r → Fin B) : ℕ :=
  ∑ i : Fin r, i.val * (a i : ℕ) * B ^ i.val

/-- Strict upper bound `baseVal a < B ^ r`. -/
theorem baseVal_lt : ∀ {r B : ℕ} (_hB : 0 < B) (a : Fin r → Fin B), baseVal a < B ^ r
  | 0, _, _, _ => by simp [baseVal]
  | r + 1, B, hB, a => by
    unfold baseVal
    rw [Fin.sum_univ_castSucc]
    have hprev : ∑ i : Fin r, (a i.castSucc : ℕ) * B ^ i.val < B ^ r :=
      baseVal_lt hB (fun i => a i.castSucc)
    have hlast : (a (Fin.last r) : ℕ) ≤ B - 1 := Nat.le_sub_one_of_lt (a (Fin.last r)).isLt
    have h1 : (a (Fin.last r) : ℕ) * B ^ r ≤ (B - 1) * B ^ r := Nat.mul_le_mul_right _ hlast
    have h2 : (B - 1) * B ^ r + B ^ r = B ^ (r + 1) := by
      rw [pow_succ']
      cases B with
      | zero => omega
      | succ b => simp [Nat.succ_mul]
    simp only [Fin.val_castSucc, Fin.val_last] at *
    omega

/-- Injectivity of base-`B` encoding `baseVal : (Fin r → Fin B) → ℕ`. -/
theorem baseVal_injective : ∀ {r B : ℕ} (_hB : 0 < B),
    Function.Injective (baseVal (r := r) (B := B))
  | 0, _, _, a, b, _ => by funext i; exact Fin.elim0 i
  | r + 1, B, hB, a, b, h => by
    unfold baseVal at h
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h
    simp only [Fin.val_castSucc, Fin.val_last] at h
    let sa := ∑ i : Fin r, (a i.castSucc : ℕ) * B ^ i.val
    let sb := ∑ i : Fin r, (b i.castSucc : ℕ) * B ^ i.val
    have h' : sa + (a (Fin.last r) : ℕ) * B ^ r = sb + (b (Fin.last r) : ℕ) * B ^ r := h
    have hsa : sa < B ^ r := baseVal_lt hB (fun i => a i.castSucc)
    have hsb : sb < B ^ r := baseVal_lt hB (fun i => b i.castSucc)
    have hlast_eq : (a (Fin.last r) : ℕ) = (b (Fin.last r) : ℕ) := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have : ((a (Fin.last r) : ℕ) + 1) * B ^ r ≤ (b (Fin.last r) : ℕ) * B ^ r :=
          Nat.mul_le_mul_right _ hlt
        nlinarith
      · have : ((b (Fin.last r) : ℕ) + 1) * B ^ r ≤ (a (Fin.last r) : ℕ) * B ^ r :=
          Nat.mul_le_mul_right _ hgt
        nlinarith
    have hs_eq : sa = sb := by nlinarith
    have hinit : (fun i : Fin r => a i.castSucc) = (fun i : Fin r => b i.castSucc) :=
      baseVal_injective hB hs_eq
    funext i
    refine Fin.lastCases ?_ ?_ i
    · exact Fin.ext hlast_eq
    · intro j
      exact congrFun hinit j

/-- Upper bound `weightedShift a ≤ (r - 1) * baseVal a`. -/
theorem weightedShift_le {r B : ℕ} (a : Fin r → Fin B) :
    weightedShift a ≤ (r - 1) * baseVal a := by
  unfold weightedShift baseVal
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hi : i.val ≤ r - 1 := Nat.le_sub_one_of_lt i.isLt
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hi)

/-- For every `j : Fin r`, the `j`-th hit offset `j * d(a) - x(a)` in `ℤ` is invariant under
setting the `j`-th digit `a j` to `0`. -/
theorem hitOffset_indep {r B : ℕ} (hB : 0 < B) (a : Fin r → Fin B) (j : Fin r) :
    (j.val : ℤ) * (baseVal a : ℤ) - (weightedShift a : ℤ) =
    (j.val : ℤ) * (baseVal (Function.update a j ⟨0, hB⟩) : ℤ) -
      (weightedShift (Function.update a j ⟨0, hB⟩) : ℤ) := by
  unfold baseVal weightedShift
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hij : i = j
  · subst hij
    simp only [Function.update_self, Nat.cast_zero, mul_zero, zero_mul, sub_zero]
    ring
  · simp only [Function.update_of_ne hij]

/-- Elementary `r`-cluster Hall obstruction at a single base `D ≡ 1 (mod (B^r)!)`. -/
theorem r_cluster_step {r D : ℕ} (hr : 2 ≤ r)
    (hD_mod : D % ((r + 1) ^ r).factorial = 1)
    (hD_ge : r * ((r + 1) ^ r).factorial * (r + 1) ^ r < D) :
    ∃ m : ℕ, 0 < m ∧
      ¬ HasDivisibleDistinctTuple
        (D + ((r + 1) ^ r).factorial * ((r + 1) ^ r - 1)) m ((r + 1) * D) := by
  let B := r + 1
  let W := (B ^ r).factorial
  have hB : 0 < B := by omega
  have hW_pos : 0 < W := Nat.factorial_pos _
  have hD_ge' : r * W * B ^ r < D := hD_ge
  let elems : List (Fin r → Fin B) := Finset.univ.toList
  let congs : List (ℕ × ℕ) :=
    elems.map (fun a => (D + W * baseVal a, D - W * weightedShift a))
  have hpos : ∀ p ∈ congs, 0 < p.1 := by
    intro p hp; rcases List.mem_map.mp hp with ⟨a, _, rfl⟩; omega
  have hcompat : ∀ p₁ ∈ congs, ∀ p₂ ∈ congs,
      (Nat.gcd p₁.1 p₂.1 : ℤ) ∣ (p₁.2 : ℤ) - (p₂.2 : ℤ) := by
    intro p₁ hp₁ p₂ hp₂
    rcases List.mem_map.mp hp₁ with ⟨a₁, _, rfl⟩
    rcases List.mem_map.mp hp₂ with ⟨a₂, _, rfl⟩
    by_cases heq : a₁ = a₂
    · subst heq; simp
    · have hcop : Nat.gcd (D + W * baseVal a₁) (D + W * baseVal a₂) = 1 := by
        by_contra hne1
        let q := (Nat.gcd (D + W * baseVal a₁) (D + W * baseVal a₂)).minFac
        have hq_prime : Nat.Prime q := Nat.minFac_prime hne1
        have hq_g : q ∣ Nat.gcd (D + W * baseVal a₁) (D + W * baseVal a₂) := Nat.minFac_dvd _
        have hq1 : q ∣ D + W * baseVal a₁ := dvd_trans hq_g (Nat.gcd_dvd_left _ _)
        have hq2 : q ∣ D + W * baseVal a₂ := dvd_trans hq_g (Nat.gcd_dvd_right _ _)
        have hq_not_W : ¬ (q ∣ W) := by
          intro hqW
          have hqD : q ∣ D := (Nat.dvd_add_left (dvd_mul_of_dvd_left hqW _)).mp hq1
          have h1 : D % q = 0 := Nat.mod_eq_zero_of_dvd hqD
          have h2 : D % W % q = D % q := Nat.mod_mod_of_dvd D hqW
          rw [hD_mod, h1, Nat.mod_eq_of_lt hq_prime.one_lt] at h2
          omega
        have hd_ne : baseVal a₁ ≠ baseVal a₂ := fun h => heq (baseVal_injective hB h)
        have hd1_lt : baseVal a₁ < B ^ r := baseVal_lt hB a₁
        have hd2_lt : baseVal a₂ < B ^ r := baseVal_lt hB a₂
        have hdiff_dvd : q ∣ W * (if baseVal a₁ ≤ baseVal a₂
            then baseVal a₂ - baseVal a₁ else baseVal a₁ - baseVal a₂) := by
          split_ifs with hle
          · have hsub : (D + W * baseVal a₂) - (D + W * baseVal a₁) =
                W * (baseVal a₂ - baseVal a₁) := by rw [Nat.mul_sub_left_distrib]; omega
            rw [← hsub]; exact Nat.dvd_sub hq2 hq1
          · have hsub : (D + W * baseVal a₁) - (D + W * baseVal a₂) =
                W * (baseVal a₁ - baseVal a₂) := by rw [Nat.mul_sub_left_distrib]; omega
            rw [← hsub]; exact Nat.dvd_sub hq1 hq2
        rcases hq_prime.dvd_mul.mp hdiff_dvd with hqW | hqdiff
        · exact hq_not_W hqW
        · have hdiff_pos : 0 < (if baseVal a₁ ≤ baseVal a₂
              then baseVal a₂ - baseVal a₁ else baseVal a₁ - baseVal a₂) := by
            split_ifs <;> omega
          have hdiff_le : (if baseVal a₁ ≤ baseVal a₂
              then baseVal a₂ - baseVal a₁ else baseVal a₁ - baseVal a₂) ≤ B ^ r := by
            split_ifs <;> omega
          exact hq_not_W
            (Nat.dvd_factorial hq_prime.pos (le_trans (Nat.le_of_dvd hdiff_pos hqdiff) hdiff_le))
      rw [hcop, Nat.cast_one]; exact one_dvd _
  rcases exists_pos_crt congs hpos hcompat with ⟨m, hm_pos, hm_dvd⟩
  have hm_all : ∀ a : Fin r → Fin B,
      D + W * baseVal a ∣ m + (D - W * weightedShift a) :=
    fun a => hm_dvd _ (List.mem_map.mpr ⟨a, Finset.mem_toList.mpr (Finset.mem_univ a), rfl⟩)
  refine ⟨m, hm_pos, ?_⟩
  have hwx_bound : ∀ a : Fin r → Fin B, W * weightedShift a < D := by
    intro a
    have h1 : weightedShift a ≤ (r - 1) * baseVal a := weightedShift_le a
    have h2 : baseVal a < B ^ r := baseVal_lt hB a
    have h3 : (r - 1) * baseVal a ≤ r * B ^ r := by
      calc (r - 1) * baseVal a ≤ r * baseVal a := Nat.mul_le_mul_right _ (Nat.sub_le r 1)
        _ ≤ r * B ^ r := Nat.mul_le_mul_left r (Nat.le_of_lt h2)
    have h4 : W * weightedShift a ≤ W * (r * B ^ r) :=
      Nat.mul_le_mul_left W (le_trans h1 h3)
    have h5 : W * (r * B ^ r) = r * W * B ^ r := by ring
    omega
  let kFn : (Fin r → Fin B) → ℕ := fun a => D + W * baseVal a
  have hk_inj : Function.Injective kFn := by
    intro a₁ a₂ h
    dsimp [kFn] at h
    have hmul : W * baseVal a₁ = W * baseVal a₂ := by omega
    exact baseVal_injective hB (Nat.eq_of_mul_eq_mul_left hW_pos hmul)
  let S : Finset ℕ := Finset.univ.image kFn
  have hS_card : S.card = B ^ r := by
    rw [Finset.card_image_of_injective _ hk_inj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin]
  let zeroAt (j : Fin r) : Finset (Fin r → Fin B) :=
    Finset.univ.filter (fun a => a j = ⟨0, hB⟩)
  let hitVal (j : Fin r) (a : Fin r → Fin B) : ℕ :=
    D - W * weightedShift a + j.val * (D + W * baseVal a)
  let H : Finset ℕ :=
    Finset.univ.biUnion (fun j : Fin r => (zeroAt j).image (hitVal j))
  have hzero_card : ∀ j : Fin r, (zeroAt j).card ≤ B ^ (r - 1) := by
    intro j
    let emb : (Fin r → Fin B) → ({i : Fin r // i ≠ j} → Fin B) := fun a i => a i.val
    have hinj : Set.InjOn emb (zeroAt j) := by
      intro a₁ ha₁ a₂ ha₂ heq
      have h1 : a₁ j = ⟨0, hB⟩ := (Finset.mem_filter.mp ha₁).2
      have h2 : a₂ j = ⟨0, hB⟩ := (Finset.mem_filter.mp ha₂).2
      funext i
      by_cases hij : i = j
      · rw [hij, h1, h2]
      · exact congrFun heq ⟨i, hij⟩
    have hle := Finset.card_le_card_of_injOn emb (fun _ _ => Finset.mem_univ _) hinj
    have hcard_sub : Fintype.card {i : Fin r // i ≠ j} = r - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcard_sub] using hle
  have hH_card : H.card < S.card := by
    have h1 : H.card ≤ ∑ j : Fin r, ((zeroAt j).image (hitVal j)).card :=
      Finset.card_biUnion_le
    have h2 : ∑ j : Fin r, ((zeroAt j).image (hitVal j)).card ≤ ∑ _j : Fin r, B ^ (r - 1) := by
      apply Finset.sum_le_sum
      intro j _
      exact le_trans Finset.card_image_le (hzero_card j)
    have h3 : (∑ _j : Fin r, B ^ (r - 1)) = r * B ^ (r - 1) := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have h4 : B ^ r = (r + 1) * B ^ (r - 1) := by
      cases r with
      | zero => omega
      | succ r' => simp [B, pow_succ']
    have hpos_pow : 0 < B ^ (r - 1) := by positivity
    rw [hS_card, h4]
    nlinarith
  apply not_hasTuple_of_hall (S := S) (H := H)
  · intro k hk
    rcases Finset.mem_image.mp hk with ⟨a, _, rfl⟩
    dsimp [kFn]; omega
  · intro k hk
    rcases Finset.mem_image.mp hk with ⟨a, _, rfl⟩
    dsimp [kFn]
    have hle : baseVal a ≤ B ^ r - 1 := Nat.le_sub_one_of_lt (baseVal_lt hB a)
    exact Nat.add_le_add_left (Nat.mul_le_mul_left W hle) D
  · exact hH_card
  · intro k hk u hu1 hu2 hku
    rcases Finset.mem_image.mp hk with ⟨a, _, rfl⟩
    dsimp [kFn] at hku ⊢
    let k0 := D + W * baseVal a
    let r0 := D - W * weightedShift a
    have hwx_lt : W * weightedShift a < D := hwx_bound a
    have hr0_le : r0 ≤ k0 := by dsimp [r0, k0]; omega
    have hdvd_diff : (k0 : ℤ) ∣ ((u - m : ℕ) : ℤ) - (r0 : ℤ) := by
      have huZ : (k0 : ℤ) ∣ (u : ℤ) := Int.ofNat_dvd.mpr hku
      have hmZ : (k0 : ℤ) ∣ (m : ℤ) + (r0 : ℤ) := by exact_mod_cast hm_all a
      have heq : ((u - m : ℕ) : ℤ) - (r0 : ℤ) = (u : ℤ) - ((m : ℤ) + (r0 : ℤ)) := by omega
      rw [heq]; exact dvd_sub huZ hmZ
    rcases hdvd_diff with ⟨q, hq⟩
    have hq_nonneg : 0 ≤ q := by
      by_contra hneg
      have hqle : q ≤ -1 := by omega
      have : ((u - m : ℕ) : ℤ) - (r0 : ℤ) ≤ -(k0 : ℤ) := by nlinarith
      omega
    have hq_lt_r : q < (r : ℤ) := by
      by_contra hge
      have hqge : (r : ℤ) ≤ q := by omega
      have hmul : (r : ℤ) * (k0 : ℤ) ≤ (k0 : ℤ) * q := by nlinarith
      have hwx_le_rd : weightedShift a ≤ r * baseVal a :=
        le_trans (weightedShift_le a) (Nat.mul_le_mul_right _ (Nat.sub_le r 1))
      have hlb : (r + 1) * D ≤ r0 + r * k0 := by
        dsimp [r0, k0]
        have hWwx : W * weightedShift a ≤ r * (W * baseVal a) := by
          calc W * weightedShift a ≤ W * (r * baseVal a) := Nat.mul_le_mul_left W hwx_le_rd
            _ = r * (W * baseVal a) := by ring
        have hmul_r : r * (D + W * baseVal a) = r * D + r * (W * baseVal a) := by ring
        have hmul_r1 : (r + 1) * D = D + r * D := by ring
        omega
      have : ((r + 1) * D : ℤ) ≤ ((u - m : ℕ) : ℤ) := by
        have hlbZ : ((r + 1) * D : ℤ) ≤ (r0 : ℤ) + (r : ℤ) * (k0 : ℤ) := by exact_mod_cast hlb
        linarith
      omega
    let j : Fin r := ⟨q.toNat, by omega⟩
    have hj_val : (j.val : ℤ) = q := Int.toNat_of_nonneg hq_nonneg
    have hu_eq : u - m = hitVal j a := by
      dsimp [hitVal]
      have : ((u - m : ℕ) : ℤ) = (r0 : ℤ) + (j.val : ℤ) * (k0 : ℤ) := by
        rw [hj_val]; linarith
      dsimp [r0, k0] at this
      exact_mod_cast this
    rw [hu_eq]
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
    let a' := Function.update a j ⟨0, hB⟩
    refine Finset.mem_image.mpr ⟨a', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [a']⟩, ?_⟩
    have hwx'_lt : W * weightedShift a' < D := hwx_bound a'
    have hind := hitOffset_indep hB a j
    dsimp [hitVal]
    have hZ : ((D - W * weightedShift a' + j.val * (D + W * baseVal a') : ℕ) : ℤ) =
        ((D - W * weightedShift a + j.val * (D + W * baseVal a) : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      have hmulW : (W : ℤ) * ((j.val : ℤ) * (baseVal a : ℤ) - (weightedShift a : ℤ)) =
          (W : ℤ) * ((j.val : ℤ) * (baseVal a' : ℤ) - (weightedShift a' : ℤ)) :=
        congrArg ((W : ℤ) * ·) hind
      linarith
    exact Int.ofNat.inj hZ

/-- **Theorem 5 (General Elementary Arbitrary-Slope `r`-Cluster Theorem):**
For every `r ≥ 2`, there is an explicit threshold `N` such that for every `n ≥ N`,
there exist `m > 0` and `L ≥ r * (n + 1)` with `¬ HasDivisibleDistinctTuple n m L`. -/
theorem erdos_711_arbitrary_linear (r : ℕ) (hr : 2 ≤ r) :
    ∃ N : ℕ, ∀ n, N ≤ n →
      ∃ m L : ℕ, 0 < m ∧ r * (n + 1) ≤ L ∧ ¬ HasDivisibleDistinctTuple n m L := by
  let B := r + 1
  let W := (B ^ r).factorial
  have hW_pos : 0 < W := Nat.factorial_pos _
  refine ⟨(r + 1) * W * (B ^ r + 1) + 1, ?_⟩
  intro n hn
  let target := n - W * (B ^ r - 1)
  have hW_sub : W * (B ^ r - 1) ≤ W * B ^ r := Nat.mul_le_mul_left W (Nat.sub_le _ _)
  have hN_exp : (r + 1) * W * (B ^ r + 1) = r * W * B ^ r + W * B ^ r + (r + 1) * W := by ring
  have htarget_ge : r * W * B ^ r + (r + 1) * W + 1 ≤ target := by
    dsimp [target]; omega
  let q := (target - 1) / W
  let D := q * W + 1
  have hD_le : D ≤ target := by
    dsimp [D, q]
    have hdiv := Nat.div_mul_le_self (target - 1) W
    omega
  have hD_gt : target - W < D := by
    dsimp [D, q]
    have hmod : (target - 1) / W * W + (target - 1) % W = target - 1 := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod (target - 1) W
    have hlt := Nat.mod_lt (target - 1) hW_pos
    omega
  have hW_ge2 : 2 ≤ W := by
    have hBr : 2 ≤ B ^ r :=
      le_trans (by omega : 2 ≤ B) (Nat.le_self_pow (by omega) B)
    calc 2 = (2 : ℕ).factorial := rfl
      _ ≤ (B ^ r).factorial := Nat.factorial_le hBr
  have hD_mod : D % W = 1 := by
    dsimp [D]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hD_big : r * W * B ^ r + r * W < D := by
    have : r * W * B ^ r + r * W + 1 ≤ target - W := by
      have : (r + 1) * W = r * W + W := by ring
      omega
    omega
  have hD_ge : r * W * B ^ r < D := by omega
  rcases r_cluster_step hr hD_mod hD_ge with ⟨m, hm_pos, hfail⟩
  refine ⟨m, (r + 1) * D, hm_pos, ?_, ?_⟩
  · have hW_add : W * (B ^ r - 1) + W = W * B ^ r := by
      have hposB : 1 ≤ B ^ r := Nat.one_le_pow _ _ (by omega)
      calc W * (B ^ r - 1) + W = W * (B ^ r - 1) + W * 1 := by ring
        _ = W * (B ^ r - 1 + 1) := by rw [← Nat.mul_add]
        _ = W * B ^ r := by rw [Nat.sub_add_cancel hposB]
    have hnD : n ≤ D + W * B ^ r := by dsimp [target] at hD_gt; omega
    have hW1 : r ≤ r * W := Nat.le_mul_of_pos_right r hW_pos
    have hD_ge_rhs : r * (W * B ^ r + 1) ≤ D := by
      have : r * (W * B ^ r + 1) = r * W * B ^ r + r := by ring
      omega
    have hlhs : r * (n + 1) ≤ r * (D + W * B ^ r + 1) := Nat.mul_le_mul_left r (by omega)
    have hrhs : r * (D + W * B ^ r + 1) = r * D + r * (W * B ^ r + 1) := by ring
    have hmul_r1 : (r + 1) * D = r * D + D := by ring
    omega
  · apply not_hasTuple_mono_n _ hfail
    change D + W * (B ^ r - 1) ≤ n
    dsimp [target] at hD_le
    omega

end GeneralCluster

end Erdos711
