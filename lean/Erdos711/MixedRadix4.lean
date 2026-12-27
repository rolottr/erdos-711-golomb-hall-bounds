import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Erdos711.Core

/-!
# 4-Cluster Colliding Mixed-Radix Engine `(12, 6, 12, B₃)` with Permutation `(0, 1, 3, 2)`

Provides:
- Zero-computation `omega`-proved hit-set cardinality bound
  `hBound B3 = 6 * (8 * B3 + 4) + 12 * (6 * B3 + 6) + 438 + 52 * B3`
  (`1566` for `B3 = 6`, `1910` for `B3 = 8`), exploiting exact carry collisions across
  all four hit clusters.
- Pure-kernel prime-power factorization + cofactor CRT verifier (`checkChunks`) using
  a balanced BST residue map (`BTree`) and bounded primorial coprimality (`P83`, `Q1..Q6`),
  requiring zero `native_decide` and zero `set_option`.
- Soundness theorem `row_sound` turning any verified chunk certificate with
  `totalLen chunks > hBound B3` into `∃ m > 0, ¬ HasDivisibleDistinctTuple (D + 864 * B3 - 1) m (5 * D)`.
-/

namespace Erdos711

/-- Balanced binary search tree mapping primes `p ≤ dMax` to chosen CRT residues `c_p`. -/
inductive BTree where
  | empty : BTree
  | node : ℕ → ℕ → BTree → BTree → BTree

/-- O(log |T|) lookup in `BTree`. -/
def BTree.lookup : BTree → ℕ → ℕ
  | .empty, _ => 0
  | .node k v l r, x =>
    if x < k then l.lookup x
    else if k < x then r.lookup x
    else v

/-- Shift magnitude `|x(d)| = 12*a₁ + 216*a₂ + 1728*a₃` for
`d = a₀ + 12*a₁ + 72*a₂ + 864*a₃` under permutation `(0, 1, 3, 2)`. -/
def xShift (d : ℕ) : ℕ :=
  let q1 := d / 12
  let a1 := q1 % 6
  let q2 := q1 / 6
  let a2 := q2 % 12
  let a3 := q2 / 12
  12 * a1 + 216 * a2 + 1728 * a3

/-- Zero-computation closed-form upper bound on the union of the 4 hit clusters for
box `(12, 6, 12, B3)`: `1566` for `B3 = 6` and `1910` for `B3 = 8`. -/
def hBound (B3 : ℕ) : ℕ :=
  6 * (8 * B3 + 4) + 12 * (6 * B3 + 6) + 438 + 52 * B3

/-- Explicit list of all 23 primes `≤ 83`. -/
def smallPrimes83 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83]

/-- Primorial `83# = ∏_{p ≤ 83} p`. -/
def P83 : ℕ := 267064515689275851355624017992790

/-- Six balanced chunks whose product is `379# = ∏_{p ≤ 379} p` (covering all primes `< 383`,
with `383^2 = 146689`). -/
def Q1 : ℕ := 304250263527210
def Q2 : ℕ := 765364544499964883824067
def Q3 : ℕ := 4135264293947915907322639261
def Q4 : ℕ := 1103291234186024097243766046339
def Q5 : ℕ := 57488960199752365090202580716057
def Q6 : ℕ := 28154986187011199158984591

/-- Fast primality test for `p ≤ 6911` (`84^2 = 7056 > 6911`). -/
def checkPrimeLe6911 (p : ℕ) : Bool :=
  smallPrimes83.contains p || (83 < p && p ≤ 6911 && Nat.gcd p P83 == 1)

/-- Fast check that cofactor `u` has no prime divisor `≤ dMax` (valid for `u < 383^2 = 146689`). -/
def checkCofactor (dMax u : ℕ) : Bool :=
  u == 1 ||
    (dMax < u && u < 146689 &&
      Nat.gcd u Q1 == 1 && Nat.gcd u Q2 == 1 && Nat.gcd u Q3 == 1 &&
      Nat.gcd u Q4 == 1 && Nat.gcd u Q5 == 1 && Nat.gcd u Q6 == 1)

/-- Check strictly increasing prime-power factorization `pfs` of `prod = (D + d) / u`
with every factor `(p, e, q)` satisfying `p ≤ dMax`, `p` prime, `e ≥ 1`, `p^e = q`,
`q ∣ prod`, and `(t.lookup p + r) % q = 0`. -/
def checkFactors (dMax : ℕ) (t : BTree) (r : ℕ) : ℕ → List (ℕ × ℕ × ℕ) → ℕ → Bool
  | _, [], prod => prod == 1
  | prev, (p, e, q) :: rest, prod =>
    prev < p && p ≤ dMax && checkPrimeLe6911 p &&
    1 ≤ e && p ^ e == q && prod % q == 0 &&
    ((t.lookup p + r) % q == 0) &&
    checkFactors dMax t r p rest (prod / q)

/-- Entry type: `(d, small_prime_power_factors, large_cofactor)`. -/
abbrev Entry := ℕ × List (ℕ × ℕ × ℕ) × ℕ

/-- Check one chunk of strictly increasing offsets `d < 864 * B3`. -/
def checkChunk (B3 : ℕ) (t : BTree) (D : ℕ) : ℕ → List Entry → Option ℕ
  | prev, [] => some prev
  | prev, (d, pfs, u) :: rest =>
    let dMax := 864 * B3 - 1
    if prev ≤ d && d < 864 * B3 then
      let k := D + d
      let r := D - xShift d
      if checkCofactor dMax u && k % u == 0 && checkFactors dMax t r 0 pfs (k / u) then
        checkChunk B3 t D (d + 1) rest
      else none
    else none

/-- Check a list of chunks in order, maintaining strict monotonicity of `d` across chunks. -/
def checkChunks (B3 : ℕ) (t : BTree) (D : ℕ) : ℕ → List (List Entry) → Bool
  | _, [] => true
  | prev, c :: cs =>
    match checkChunk B3 t D prev c with
    | some nxt => checkChunks B3 t D nxt cs
    | none => false

/-- Total entry count across chunks. -/
def totalLen : List (List Entry) → ℕ
  | [] => 0
  | c :: cs => c.length + totalLen cs

/-! ### Prime & Cofactor Soundness Lemmas -/

private def allRange : ℕ → ℕ → (ℕ → Bool) → Bool
  | _, 0, _ => true
  | lo, len + 1, f => f lo && allRange (lo + 1) len f

private theorem allRange_sound {lo len : ℕ} {f : ℕ → Bool}
    (h : allRange lo len f = true) : ∀ k, lo ≤ k → k < lo + len → f k = true := by
  induction len generalizing lo with
  | zero => intro k h1 h2; omega
  | succ m ih =>
    simp only [allRange, Bool.and_eq_true] at h
    intro k h1 h2
    by_cases heq : k = lo
    · subst heq; exact h.1
    · exact ih h.2 k (by omega) (by omega)

/-- Fast decidable prime check for `p < 400` (`20^2 = 400`, using primes `≤ 19`). -/
private def isSmallComposite (p : ℕ) : Bool :=
  p < 2 ||
  (p > 2 && p % 2 == 0) || (p > 3 && p % 3 == 0) || (p > 5 && p % 5 == 0) ||
  (p > 7 && p % 7 == 0) || (p > 11 && p % 11 == 0) || (p > 13 && p % 13 == 0) ||
  (p > 17 && p % 17 == 0) || (p > 19 && p % 19 == 0)

private theorem not_prime_of_isSmallComposite {p : ℕ} (h : isSmallComposite p = true) :
    ¬ Nat.Prime p := by
  intro hp
  unfold isSmallComposite at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have h2 := hp.two_le
  have hstep : ∀ d : ℕ, 2 ≤ d → d < p → p % d = 0 → False := by
    intro d hd1 hd2 hmod
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h1 <;> omega
  rcases h with (((((((h | ⟨a, b⟩) | ⟨a, b⟩) | ⟨a, b⟩) | ⟨a, b⟩) | ⟨a, b⟩) | ⟨a, b⟩) | ⟨a, b⟩) | ⟨a, b⟩
  · omega
  · exact hstep 2 (by omega) a b
  · exact hstep 3 (by omega) a b
  · exact hstep 5 (by omega) a b
  · exact hstep 7 (by omega) a b
  · exact hstep 11 (by omega) a b
  · exact hstep 13 (by omega) a b
  · exact hstep 17 (by omega) a b
  · exact hstep 19 (by omega) a b

private theorem smallPrimes83_all_prime : ∀ p ∈ smallPrimes83, Nat.Prime p := by
  decide

private theorem smallPrimes83_all_dvd_P83 : ∀ p ∈ smallPrimes83, p ∣ P83 := by
  decide

private theorem check_le_83_a : allRange 0 42 (fun p => isSmallComposite p || smallPrimes83.contains p) = true := rfl
private theorem check_le_83_b : allRange 42 42 (fun p => isSmallComposite p || smallPrimes83.contains p) = true := rfl

private theorem prime_le_83_mem {p : ℕ} (hp_lt : p < 84) (hp : Nat.Prime p) :
    p ∈ smallPrimes83 := by
  have hbool : (isSmallComposite p || smallPrimes83.contains p) = true := by
    by_cases h42 : p < 42
    · exact allRange_sound check_le_83_a p (by omega) h42
    · exact allRange_sound check_le_83_b p (by omega) (by omega)
  simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hbool
  rcases hbool with hcomp | hmem
  · exact absurd hp (not_prime_of_isSmallComposite hcomp)
  · exact hmem

theorem prime_of_checkPrimeLe6911 {p : ℕ} (h : checkPrimeLe6911 p = true) : Nat.Prime p := by
  unfold checkPrimeLe6911 at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.contains_eq_mem] at h
  rcases h with hmem | ⟨⟨hgt, hle⟩, hgcd⟩
  · exact smallPrimes83_all_prime p hmem
  · have hp_ne1 : p ≠ 1 := by omega
    by_contra hnot
    let q := p.minFac
    have hq_prime : Nat.Prime q := Nat.minFac_prime hp_ne1
    have hq_dvd : q ∣ p := Nat.minFac_dvd p
    have hq_sq : q * q ≤ p := by
      have := Nat.minFac_sq_le_self (by omega : 0 < p) hnot
      simpa [sq] using this
    have hq_le83 : q ≤ 83 := by nlinarith
    have hq_mem : q ∈ smallPrimes83 := prime_le_83_mem (by omega) hq_prime
    have hq_P83 : q ∣ P83 := smallPrimes83_all_dvd_P83 q hq_mem
    have hq_gcd : q ∣ Nat.gcd p P83 := Nat.dvd_gcd hq_dvd hq_P83
    rw [hgcd] at hq_gcd
    have := Nat.le_of_dvd (by omega) hq_gcd
    have := hq_prime.two_le
    omega

private def checkDvdQ (p : ℕ) : Bool :=
  isSmallComposite p ||
  (Q1 % p == 0) || (Q2 % p == 0) || (Q3 % p == 0) ||
  (Q4 % p == 0) || (Q5 % p == 0) || (Q6 % p == 0)

private theorem check_Q_0 : allRange 0 50 checkDvdQ = true := rfl
private theorem check_Q_1 : allRange 50 50 checkDvdQ = true := rfl
private theorem check_Q_2 : allRange 100 50 checkDvdQ = true := rfl
private theorem check_Q_3 : allRange 150 50 checkDvdQ = true := rfl
private theorem check_Q_4 : allRange 200 50 checkDvdQ = true := rfl
private theorem check_Q_5 : allRange 250 50 checkDvdQ = true := rfl
private theorem check_Q_6 : allRange 300 50 checkDvdQ = true := rfl
private theorem check_Q_7 : allRange 350 33 checkDvdQ = true := rfl

private theorem prime_le_382_dvd_Q {p : ℕ} (hp_lt : p < 383) (hp : Nat.Prime p) :
    p ∣ Q1 ∨ p ∣ Q2 ∨ p ∣ Q3 ∨ p ∣ Q4 ∨ p ∣ Q5 ∨ p ∣ Q6 := by
  have hbool : checkDvdQ p = true := by
    by_cases h1 : p < 50
    · exact allRange_sound check_Q_0 p (by omega) h1
    · by_cases h2 : p < 100
      · exact allRange_sound check_Q_1 p (by omega) h2
      · by_cases h3 : p < 150
        · exact allRange_sound check_Q_2 p (by omega) h3
        · by_cases h4 : p < 200
          · exact allRange_sound check_Q_3 p (by omega) h4
          · by_cases h5 : p < 250
            · exact allRange_sound check_Q_4 p (by omega) h5
            · by_cases h6 : p < 300
              · exact allRange_sound check_Q_5 p (by omega) h6
              · by_cases h7 : p < 350
                · exact allRange_sound check_Q_6 p (by omega) h7
                · exact allRange_sound check_Q_7 p (by omega) (by omega)
  unfold checkDvdQ at hbool
  simp only [Bool.or_eq_true, beq_iff_eq] at hbool
  rcases hbool with (((((hc | h1) | h2) | h3) | h4) | h5) | h6
  · exact absurd hp (not_prime_of_isSmallComposite hc)
  · exact Or.inl (Nat.dvd_of_mod_eq_zero h1)
  · exact Or.inr (Or.inl (Nat.dvd_of_mod_eq_zero h2))
  · exact Or.inr (Or.inr (Or.inl (Nat.dvd_of_mod_eq_zero h3)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Nat.dvd_of_mod_eq_zero h4))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Nat.dvd_of_mod_eq_zero h5)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Nat.dvd_of_mod_eq_zero h6)))))

theorem no_small_prime_of_checkCofactor {dMax u : ℕ}
    (hu : checkCofactor dMax u = true) :
    ∀ p : ℕ, Nat.Prime p → p ≤ dMax → ¬ (p ∣ u) := by
  unfold checkCofactor at hu
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hu
  intro p hp hple hpdvd
  rcases hu with rfl | ⟨⟨⟨⟨⟨⟨⟨hgt, hlt⟩, hg1⟩, hg2⟩, hg3⟩, hg4⟩, hg5⟩, hg6⟩
  · have := Nat.le_of_dvd (by omega) hpdvd
    have := hp.two_le
    omega
  · have hnot_le382 : ∀ q : ℕ, Nat.Prime q → q ≤ 382 → ¬ (q ∣ u) := by
      intro q hq hqle hqdvd
      have hqQ := prime_le_382_dvd_Q (by omega) hq
      have hq1 : q ≤ 1 := by
        rcases hqQ with h | h | h | h | h | h
        · exact Nat.le_of_dvd (by omega) (hg1 ▸ Nat.dvd_gcd hqdvd h)
        · exact Nat.le_of_dvd (by omega) (hg2 ▸ Nat.dvd_gcd hqdvd h)
        · exact Nat.le_of_dvd (by omega) (hg3 ▸ Nat.dvd_gcd hqdvd h)
        · exact Nat.le_of_dvd (by omega) (hg4 ▸ Nat.dvd_gcd hqdvd h)
        · exact Nat.le_of_dvd (by omega) (hg5 ▸ Nat.dvd_gcd hqdvd h)
        · exact Nat.le_of_dvd (by omega) (hg6 ▸ Nat.dvd_gcd hqdvd h)
      have := hq.two_le
      omega
    by_cases hp382 : p ≤ 382
    · exact hnot_le382 p hp hp382 hpdvd
    · rcases hpdvd with ⟨v, hv⟩
      have hv_ge2 : 2 ≤ v := by nlinarith
      let q := v.minFac
      have hq_prime : Nat.Prime q := Nat.minFac_prime (by omega)
      have hq_dvd_v : q ∣ v := Nat.minFac_dvd v
      have hq_dvd_u : q ∣ u := dvd_trans hq_dvd_v ⟨p, by linarith⟩
      have hq_le_v : q ≤ v := Nat.le_of_dvd (by omega) hq_dvd_v
      have hq_le382 : q ≤ 382 := by nlinarith
      exact hnot_le382 q hq_prime hq_le382 hq_dvd_u

/-! ### Prime-Power Factorization Checker Soundness -/

theorem checkFactors_sound {dMax : ℕ} {t : BTree} {r : ℕ} :
    ∀ {prev : ℕ} {pfs : List (ℕ × ℕ × ℕ)} {prod : ℕ},
      checkFactors dMax t r prev pfs prod = true →
      0 < prod ∧
      ∀ p e : ℕ, Nat.Prime p → prev < p → p ^ e ∣ prod → p ^ e ∣ (t.lookup p + r) := by
  intro prev pfs
  induction pfs generalizing prev with
  | nil =>
    intro prod h
    simp only [checkFactors, beq_iff_eq] at h
    subst h
    refine ⟨by omega, ?_⟩
    intro p e hp _ hpe
    have hle : p ^ e ≤ 1 := Nat.le_of_dvd (by omega) hpe
    by_cases he : e = 0
    · rw [he, pow_zero]; exact one_dvd _
    · have : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
      omega
  | cons hd tl ih =>
    rcases hd with ⟨p₀, e₀, q₀⟩
    intro prod h
    simp only [checkFactors, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨hprev, hp0_le⟩, hp0_check⟩, he0⟩, hq0_eq⟩, hmod_q0⟩, hres⟩, htl⟩
    have hp0_prime : Nat.Prime p₀ := prime_of_checkPrimeLe6911 hp0_check
    have hq0_pos : 0 < q₀ := by
      rw [← hq0_eq]; exact pow_pos hp0_prime.pos e₀
    have hq0_dvd : q₀ ∣ prod := Nat.dvd_of_mod_eq_zero hmod_q0
    rcases ih htl with ⟨hdiv_pos, htl_sound⟩
    have hprod_eq : q₀ * (prod / q₀) = prod := Nat.mul_div_cancel' hq0_dvd
    refine ⟨by nlinarith, ?_⟩
    intro p e hp hprev_p hpe_prod
    by_cases heq : p = p₀
    · subst p
      -- Every prime factor of prod / q₀ is > p₀! Wait: we need p₀ ∤ (prod / q₀)!
      have hp0_ndvd : ¬ (p₀ ∣ prod / q₀) := by
        -- Apply a helper: every prime factor of prod / q₀ is > p₀!
        have hall_gt : ∀ {prev' : ℕ} {l : List (ℕ × ℕ × ℕ)} {m : ℕ},
            checkFactors dMax t r prev' l m = true →
            ∀ q : ℕ, Nat.Prime q → q ∣ m → prev' < q := by
          intro prev' l
          induction l generalizing prev' with
          | nil =>
            intro m hm q hq hqm
            simp only [checkFactors, beq_iff_eq] at hm
            subst hm
            have := Nat.le_of_dvd (by omega) hqm
            have := hq.two_le
            omega
          | cons hd' tl' ih' =>
            rcases hd' with ⟨p', e', q'⟩
            intro m hm q hq hqm
            simp only [checkFactors, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
            rcases hm with ⟨⟨⟨⟨⟨⟨⟨h1, _⟩, h2⟩, _⟩, h4⟩, h5⟩, _⟩, h7⟩
            have hq'_dvd : q' ∣ m := Nat.dvd_of_mod_eq_zero h5
            have hm_eq : q' * (m / q') = m := Nat.mul_div_cancel' hq'_dvd
            rw [← hm_eq] at hqm
            rcases hq.dvd_mul.mp hqm with hq_q' | hq_rest
            · rw [← h4] at hq_q'
              have hq_p' : q ∣ p' := hq.dvd_of_dvd_pow hq_q'
              have hp'_prime : Nat.Prime p' := prime_of_checkPrimeLe6911 h2
              have : q = p' := (Nat.prime_dvd_prime_iff_eq hq hp'_prime).mp hq_p'
              omega
            · exact lt_trans h1 (ih' h7 q hq hq_rest)
        intro hdvd
        have := hall_gt htl p₀ hp0_prime hdvd
        omega
      have hcop : Nat.Coprime (p₀ ^ e) (prod / q₀) :=
        (hp0_prime.coprime_iff_not_dvd.mpr hp0_ndvd).pow_left e
      rw [← hprod_eq] at hpe_prod
      have hpe_q0 : p₀ ^ e ∣ q₀ := hcop.dvd_of_dvd_mul_right hpe_prod
      exact dvd_trans hpe_q0 (Nat.dvd_of_mod_eq_zero hres)
    · -- p ≠ p₀: since q₀ = p₀^e₀, Coprime (p^e) q₀, so p^e ∣ prod / q₀!
      have hcop_pp0 : Nat.Coprime p p₀ :=
        (Nat.coprime_primes hp hp0_prime).mpr heq
      have hcop : Nat.Coprime (p ^ e) q₀ := by
        rw [← hq0_eq]; exact hcop_pp0.pow e e₀
      rw [← hprod_eq] at hpe_prod
      have hpe_rest : p ^ e ∣ prod / q₀ := hcop.dvd_of_dvd_mul_left hpe_prod
      -- Wait: if p < p₀, could p^e divide prod / q₀? Only if e = 0!
      by_cases he0 : e = 0
      · rw [he0, pow_zero]; exact one_dvd _
      · -- Show p₀ < p since p ∣ prod / q₀
        have hp_dvd_rest : p ∣ prod / q₀ := dvd_trans (dvd_pow_self p he0) hpe_rest
        have hall_gt : ∀ {prev' : ℕ} {l : List (ℕ × ℕ × ℕ)} {m : ℕ},
            checkFactors dMax t r prev' l m = true →
            ∀ q : ℕ, Nat.Prime q → q ∣ m → prev' < q := by
          intro prev' l
          induction l generalizing prev' with
          | nil =>
            intro m hm q hq hqm
            simp only [checkFactors, beq_iff_eq] at hm
            subst hm
            have := Nat.le_of_dvd (by omega) hqm
            have := hq.two_le
            omega
          | cons hd' tl' ih' =>
            rcases hd' with ⟨p', e', q'⟩
            intro m hm q hq hqm
            simp only [checkFactors, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
            rcases hm with ⟨⟨⟨⟨⟨⟨⟨h1, _⟩, h2⟩, _⟩, h4⟩, h5⟩, _⟩, h7⟩
            have hq'_dvd : q' ∣ m := Nat.dvd_of_mod_eq_zero h5
            have hm_eq : q' * (m / q') = m := Nat.mul_div_cancel' hq'_dvd
            rw [← hm_eq] at hqm
            rcases hq.dvd_mul.mp hqm with hq_q' | hq_rest
            · rw [← h4] at hq_q'
              have hq_p' : q ∣ p' := hq.dvd_of_dvd_pow hq_q'
              have hp'_prime : Nat.Prime p' := prime_of_checkPrimeLe6911 h2
              have : q = p' := (Nat.prime_dvd_prime_iff_eq hq hp'_prime).mp hq_p'
              omega
            · exact lt_trans h1 (ih' h7 q hq hq_rest)
        have hp_gt : p₀ < p := hall_gt htl p hp hp_dvd_rest
        exact htl_sound p e hp hp_gt hpe_rest

/-! ### Chunk Extraction & Pairwise CRT Compatibility -/

/-- Flatten chunks into the list of offsets `d`. -/
def flattenOffsets : List (List Entry) → List ℕ
  | [] => []
  | c :: cs => c.map Prod.fst ++ flattenOffsets cs

theorem flattenOffsets_length (cs : List (List Entry)) :
    (flattenOffsets cs).length = totalLen cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp [flattenOffsets, totalLen, ih]

/-- Soundness of one chunk: extracts strictly increasing offsets in `[prev, nxt)` where every
offset satisfies `d < 864 * B3` and prime-power residue compatibility with `t`. -/
theorem checkChunk_sound {B3 : ℕ} {t : BTree} {D : ℕ} :
    ∀ {prev nxt : ℕ} {c : List Entry},
      checkChunk B3 t D prev c = some nxt →
      prev ≤ nxt ∧
      (c.map Prod.fst).Pairwise (· < ·) ∧
      (∀ d ∈ c.map Prod.fst, prev ≤ d ∧ d < nxt ∧ d < 864 * B3 ∧
        ∀ p e : ℕ, Nat.Prime p → p ≤ 864 * B3 - 1 →
          p ^ e ∣ (D + d) → p ^ e ∣ (t.lookup p + (D - xShift d))) := by
  intro prev nxt c
  induction c generalizing prev with
  | nil =>
    intro h
    simp only [checkChunk, Option.some.injEq] at h
    subst h
    exact ⟨le_refl _, List.Pairwise.nil, fun _ hm => by simp at hm⟩
  | cons hd tl ih =>
    rcases hd with ⟨d, pfs, u⟩
    intro h
    simp only [checkChunk] at h
    split_ifs at h with h1 h2
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      rcases h1 with ⟨hprev_d, hd_lt⟩
      rcases h2 with ⟨⟨hcof, hmod_u⟩, hfac⟩
      rcases ih h with ⟨hd1_le, hpw_tl, hmem_tl⟩
      have hu_dvd : u ∣ D + d := Nat.dvd_of_mod_eq_zero hmod_u
      have hfac_s := checkFactors_sound hfac
      have hu_eq : u * ((D + d) / u) = D + d := Nat.mul_div_cancel' hu_dvd
      have hres_d : ∀ p e : ℕ, Nat.Prime p → p ≤ 864 * B3 - 1 →
          p ^ e ∣ (D + d) → p ^ e ∣ (t.lookup p + (D - xShift d)) := by
        intro p e hp hple hpe
        have hndvd_u : ¬ (p ∣ u) := no_small_prime_of_checkCofactor hcof p hp hple
        have hcop_u : Nat.Coprime (p ^ e) u :=
          (hp.coprime_iff_not_dvd.mpr hndvd_u).pow_left e
        rw [← hu_eq] at hpe
        have hpe_div : p ^ e ∣ (D + d) / u := hcop_u.dvd_of_dvd_mul_left hpe
        exact hfac_s.2 p e hp hp.pos hpe_div
      refine ⟨by omega, ?_, ?_⟩
      · simp only [List.map_cons, List.pairwise_cons]
        refine ⟨?_, hpw_tl⟩
        intro d' hd'
        have := (hmem_tl d' hd').1
        omega
      · intro d' hd'
        simp only [List.map_cons, List.mem_cons] at hd'
        rcases hd' with rfl | hd'_tl
        · exact ⟨hprev_d, by omega, hd_lt, hres_d⟩
        · rcases hmem_tl d' hd'_tl with ⟨a, b, c', e'⟩
          exact ⟨by omega, b, c', e'⟩
    -- end checkChunk_sound

/-- Soundness across all chunks. -/
theorem checkChunks_sound {B3 : ℕ} {t : BTree} {D : ℕ} :
    ∀ {prev : ℕ} {cs : List (List Entry)},
      checkChunks B3 t D prev cs = true →
      (flattenOffsets cs).Pairwise (· < ·) ∧
      (∀ d ∈ flattenOffsets cs, prev ≤ d ∧ d < 864 * B3 ∧
        ∀ p e : ℕ, Nat.Prime p → p ≤ 864 * B3 - 1 →
          p ^ e ∣ (D + d) → p ^ e ∣ (t.lookup p + (D - xShift d))) := by
  intro prev cs
  induction cs generalizing prev with
  | nil =>
    intro _
    exact ⟨List.Pairwise.nil, fun _ h => by simp [flattenOffsets] at h⟩
  | cons c rest ih =>
    intro h
    simp only [checkChunks] at h
    cases hc : checkChunk B3 t D prev c with
    | none => rw [hc] at h; simp at h
    | some nxt =>
      rw [hc] at h
      rcases checkChunk_sound hc with ⟨hprev_nxt, hpw_c, hmem_c⟩
      rcases ih h with ⟨hpw_r, hmem_r⟩
      refine ⟨?_, ?_⟩
      · simp only [flattenOffsets, List.pairwise_append]
        refine ⟨hpw_c, hpw_r, ?_⟩
        intro d₁ hd₁ d₂ hd₂
        have h1 := (hmem_c d₁ hd₁).2.1
        have h2 := (hmem_r d₂ hd₂).1
        omega
      · intro d hd
        simp only [flattenOffsets, List.mem_append] at hd
        rcases hd with hd1 | hd2
        · rcases hmem_c d hd1 with ⟨a, _, b, c'⟩
          exact ⟨a, b, c'⟩
        · rcases hmem_r d hd2 with ⟨a, b, c'⟩
          exact ⟨by omega, b, c'⟩

/-! ### Zero-Computation 4-Cluster Hit-Set Bound -/

private def clusterH0 (B3 D : ℕ) : Finset ℕ :=
  ((Finset.range 6) ×ˢ (Finset.range (8 * B3 + 4))).image (fun p => D - 12 * (p.1 + 18 * p.2))

private def clusterH1 (B3 D : ℕ) : Finset ℕ :=
  ((Finset.range 12) ×ˢ (Finset.range (6 * B3 + 6))).image (fun p => 2 * D + p.1 - 144 * p.2)

private def clusterH2 (D : ℕ) : Finset ℕ :=
  ((Finset.range 6) ×ˢ (Finset.range 73)).image (fun p => 3 * D - 792 + 2 * (73 * p.1 + p.2))

private def clusterH3 (B3 D : ℕ) : Finset ℕ :=
  ((Finset.range 52) ×ˢ (Finset.range B3)).image (fun p => 4 * D + 3 * p.1 + 864 * p.2)

private theorem mixedRadix4_hit_arith {B3 D d x m a a0 a1 a2 a3 : ℕ}
    (hD : 1728 * B3 + 2500 ≤ D)
    (ha0 : a0 < 12) (ha1 : a1 < 6) (ha2 : a2 < 12) (ha3 : a3 < B3)
    (hd_eq : d = a0 + 12 * a1 + 72 * a2 + 864 * a3)
    (hx_eq : x = 12 * a1 + 216 * a2 + 1728 * a3)
    (hcong : (D + d) ∣ (m + (D - x)))
    (hm1 : m < a) (hm2 : a < m + 5 * D) (hka : (D + d) ∣ a) :
    (a - m = D - 12 * (a1 + 18 * (a2 + 8 * a3))) ∨
    (a - m = 2 * D + a0 - 144 * (a2 + 6 * a3)) ∨
    (a - m = 3 * D - 792 + 2 * (a0 + 6 * a1 + 36 * (11 - a2))) ∨
    (a - m = 4 * D + 3 * (a0 + 8 * a1) + 864 * a3) := by
  have hx_lt_D : x < D := by omega
  have hdvd_diff : ((D + d : ℕ) : ℤ) ∣ ((a - m : ℕ) : ℤ) - ((D - x : ℕ) : ℤ) := by
    have h1 : ((D + d : ℕ) : ℤ) ∣ (a : ℤ) := Int.ofNat_dvd.mpr hka
    have h2 : ((D + d : ℕ) : ℤ) ∣ (m : ℤ) + ((D - x : ℕ) : ℤ) := by exact_mod_cast hcong
    have heq : ((a - m : ℕ) : ℤ) - ((D - x : ℕ) : ℤ) = (a : ℤ) - ((m : ℤ) + ((D - x : ℕ) : ℤ)) := by omega
    rw [heq]; exact dvd_sub h1 h2
  rcases hdvd_diff with ⟨q, hq⟩
  have hq_nonneg : 0 ≤ q := by
    by_contra hneg
    have hqle : q ≤ -1 := by omega
    have : ((a - m : ℕ) : ℤ) - ((D - x : ℕ) : ℤ) ≤ -((D + d : ℕ) : ℤ) := by nlinarith
    omega
  have hq_lt4 : q < 4 := by
    by_contra hge
    have hqge : 4 ≤ q := by omega
    have hmul : 4 * ((D + d : ℕ) : ℤ) ≤ ((D + d : ℕ) : ℤ) * q := by nlinarith
    have h4k_ge : 5 * D ≤ (D - x) + 4 * (D + d) := by omega
    have hlb : (5 * D : ℤ) ≤ ((D - x : ℕ) : ℤ) + 4 * ((D + d : ℕ) : ℤ) := by exact_mod_cast h4k_ge
    omega
  by_cases hq0 : q = 0
  · left; rw [hq0] at hq; omega
  · by_cases hq1 : q = 1
    · right; left; rw [hq1] at hq; omega
    · by_cases hq2 : q = 2
      · right; right; left; rw [hq2] at hq; omega
      · have hq3 : q = 3 := by omega
        right; right; right; rw [hq3] at hq; omega

/-- Exact 4-cluster hit-set upper bound `|H| ≤ hBound B3` for box `(12, 6, 12, B3)`
with permutation `(0, 1, 3, 2)`. Zero kernel enumeration; proved purely by `omega`. -/
theorem mixedRadix4_hit_set {B3 D : ℕ} (hB3 : 1 ≤ B3) (hD : 1728 * B3 + 2500 ≤ D) :
    ∃ H : Finset ℕ, H.card ≤ hBound B3 ∧
      ∀ d m : ℕ, d < 864 * B3 →
        (D + d) ∣ (m + (D - xShift d)) →
        ∀ a : ℕ, m < a → a < m + 5 * D → (D + d) ∣ a → a - m ∈ H := by
  have hH0 : (clusterH0 B3 D).card ≤ 6 * (8 * B3 + 4) := by
    unfold clusterH0
    calc _ ≤ ((Finset.range 6) ×ˢ (Finset.range (8 * B3 + 4))).card := Finset.card_image_le
      _ = 6 * (8 * B3 + 4) := by simp [Finset.card_product]
  have hH1 : (clusterH1 B3 D).card ≤ 12 * (6 * B3 + 6) := by
    unfold clusterH1
    calc _ ≤ ((Finset.range 12) ×ˢ (Finset.range (6 * B3 + 6))).card := Finset.card_image_le
      _ = 12 * (6 * B3 + 6) := by simp [Finset.card_product]
  have hH2 : (clusterH2 D).card ≤ 438 := by
    unfold clusterH2
    calc _ ≤ ((Finset.range 6) ×ˢ (Finset.range 73)).card := Finset.card_image_le
      _ = 438 := by simp [Finset.card_product]
  have hH3 : (clusterH3 B3 D).card ≤ 52 * B3 := by
    unfold clusterH3
    calc _ ≤ ((Finset.range 52) ×ˢ (Finset.range B3)).card := Finset.card_image_le
      _ = 52 * B3 := by simp [Finset.card_product]
  have hcard : (clusterH0 B3 D ∪ (clusterH1 B3 D ∪ (clusterH2 D ∪ clusterH3 B3 D))).card ≤ hBound B3 := by
    have hu1 := Finset.card_union_le (clusterH2 D) (clusterH3 B3 D)
    have hu2 := Finset.card_union_le (clusterH1 B3 D) (clusterH2 D ∪ clusterH3 B3 D)
    have hu3 := Finset.card_union_le (clusterH0 B3 D) (clusterH1 B3 D ∪ (clusterH2 D ∪ clusterH3 B3 D))
    dsimp [hBound]
    omega
  refine ⟨clusterH0 B3 D ∪ (clusterH1 B3 D ∪ (clusterH2 D ∪ clusterH3 B3 D)), hcard, ?_⟩
  intro d m hd hcong a ha1 ha2 hka
  have ha0 : d % 12 < 12 := Nat.mod_lt d (by omega)
  have ha1_lt : (d / 12) % 6 < 6 := Nat.mod_lt (d / 12) (by omega)
  have ha2_lt : ((d / 12) / 6) % 12 < 12 := Nat.mod_lt ((d / 12) / 6) (by omega)
  have ha3_lt : ((d / 12) / 6) / 12 < B3 := by omega
  have hd_eq : d = d % 12 + 12 * ((d / 12) % 6) + 72 * (((d / 12) / 6) % 12) + 864 * (((d / 12) / 6) / 12) := by omega
  have harith := mixedRadix4_hit_arith hD ha0 ha1_lt ha2_lt ha3_lt hd_eq rfl hcong ha1 ha2 hka
  simp only [Finset.mem_union]
  rcases harith with h0 | h1 | h2 | h3
  · left
    rw [h0]; unfold clusterH0
    exact Finset.mem_image.mpr ⟨((d / 12) % 6, (((d / 12) / 6) % 12) + 8 * (((d / 12) / 6) / 12)),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha1_lt, Finset.mem_range.mpr (by omega)⟩, rfl⟩
  · right; left
    rw [h1]; unfold clusterH1
    exact Finset.mem_image.mpr ⟨(d % 12, (((d / 12) / 6) % 12) + 6 * (((d / 12) / 6) / 12)),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha0, Finset.mem_range.mpr (by omega)⟩, rfl⟩
  · right; right; left
    rw [h2]; unfold clusterH2
    let u := d % 12 + 6 * ((d / 12) % 6) + 36 * (11 - (((d / 12) / 6) % 12))
    have hu : u < 438 := by dsimp [u]; omega
    refine Finset.mem_image.mpr ⟨(u / 73, u % 73),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, ?_⟩
    dsimp only
    have hdiv : 73 * (u / 73) + u % 73 = u := Nat.div_add_mod u 73
    rw [hdiv]
  · right; right; right
    rw [h3]; unfold clusterH3
    exact Finset.mem_image.mpr ⟨(d % 12 + 8 * ((d / 12) % 6), ((d / 12) / 6) / 12),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr ha3_lt⟩, rfl⟩

/-! ### Main Row Soundness Theorem -/

/-- Any verified chunk certificate for `(B3, tree, D, chunks)` with `totalLen chunks > hBound B3`
proves `∃ m > 0, ¬ HasDivisibleDistinctTuple (D + 864 * B3 - 1) m (5 * D)`. -/
theorem row_sound {B3 D : ℕ} {tree : BTree} {chunks : List (List Entry)}
    (hB3 : 1 ≤ B3) (hD : 1728 * B3 + 2500 ≤ D)
    (hcheck : checkChunks B3 tree D 0 chunks = true)
    (hlen : hBound B3 < totalLen chunks) :
    ∃ m : ℕ, 0 < m ∧ ¬ HasDivisibleDistinctTuple (D + 864 * B3 - 1) m (5 * D) := by
  rcases checkChunks_sound hcheck with ⟨hpw, hmem⟩
  let ds := flattenOffsets chunks
  have hnodup : ds.Nodup := hpw.imp (fun h => Nat.ne_of_lt h)
  let congs : List (ℕ × ℕ) := ds.map (fun d => (D + d, D - xShift d))
  have hpos : ∀ p ∈ congs, 0 < p.1 := by
    intro p hp; rcases List.mem_map.mp hp with ⟨d, _, rfl⟩; omega
  have hcompat : ∀ p₁ ∈ congs, ∀ p₂ ∈ congs,
      (Nat.gcd p₁.1 p₂.1 : ℤ) ∣ (p₁.2 : ℤ) - (p₂.2 : ℤ) := by
    intro p₁ hp₁ p₂ hp₂
    rcases List.mem_map.mp hp₁ with ⟨d₁, hd₁, rfl⟩
    rcases List.mem_map.mp hp₂ with ⟨d₂, hd₂, rfl⟩
    by_cases heq : d₁ = d₂
    · subst heq; simp
    · -- Prove (gcd (D + d₁) (D + d₂) : ℤ) ∣ (D - xShift d₁ : ℤ) - (D - xShift d₂ : ℤ)
      -- via prime-power divisors of g = gcd (D + d₁) (D + d₂)!
      have hgcd_pos : 1 ≤ Nat.gcd (D + d₁) (D + d₂) := Nat.gcd_pos_of_pos_left _ (by omega)
      apply int_dvd_of_prime_pow_dvd hgcd_pos
      intro p e hp hpe
      by_cases he0 : e = 0
      · rw [he0, pow_zero]; exact one_dvd _
      · have hp_dvd_g : p ∣ Nat.gcd (D + d₁) (D + d₂) := dvd_trans (dvd_pow_self p he0) hpe
        have hp_d1 : p ∣ D + d₁ := dvd_trans hp_dvd_g (Nat.gcd_dvd_left _ _)
        have hp_d2 : p ∣ D + d₂ := dvd_trans hp_dvd_g (Nat.gcd_dvd_right _ _)
        have hd1_lt := (hmem d₁ hd₁).2.1
        have hd2_lt := (hmem d₂ hd₂).2.1
        have hp_le : p ≤ 864 * B3 - 1 := by
          rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
          · have hsub : (D + d₂) - (D + d₁) = d₂ - d₁ := by omega
            have hdvd : p ∣ d₂ - d₁ := hsub ▸ Nat.dvd_sub hp_d2 hp_d1
            exact le_trans (Nat.le_of_dvd (by omega) hdvd) (by omega)
          · have hsub : (D + d₁) - (D + d₂) = d₁ - d₂ := by omega
            have hdvd : p ∣ d₁ - d₂ := hsub ▸ Nat.dvd_sub hp_d1 hp_d2
            exact le_trans (Nat.le_of_dvd (by omega) hdvd) (by omega)
        have hpe1 : p ^ e ∣ tree.lookup p + (D - xShift d₁) :=
          (hmem d₁ hd₁).2.2 p e hp hp_le (dvd_trans hpe (Nat.gcd_dvd_left _ _))
        have hpe2 : p ^ e ∣ tree.lookup p + (D - xShift d₂) :=
          (hmem d₂ hd₂).2.2 p e hp hp_le (dvd_trans hpe (Nat.gcd_dvd_right _ _))
        have h1Z : (p ^ e : ℤ) ∣ (tree.lookup p : ℤ) + ((D - xShift d₁ : ℕ) : ℤ) := by
          exact_mod_cast hpe1
        have h2Z : (p ^ e : ℤ) ∣ (tree.lookup p : ℤ) + ((D - xShift d₂ : ℕ) : ℤ) := by
          exact_mod_cast hpe2
        have hsubZ : ((D - xShift d₁ : ℕ) : ℤ) - ((D - xShift d₂ : ℕ) : ℤ) =
            ((tree.lookup p : ℤ) + ((D - xShift d₁ : ℕ) : ℤ)) -
            ((tree.lookup p : ℤ) + ((D - xShift d₂ : ℕ) : ℤ)) := by ring
        rw [hsubZ]
        exact dvd_sub h1Z h2Z
  rcases exists_pos_crt congs hpos hcompat with ⟨m, hm_pos, hm_dvd⟩
  rcases mixedRadix4_hit_set hB3 hD with ⟨H, hH_card, hH_cover⟩
  let S : Finset ℕ := (ds.map (fun d => D + d)).toFinset
  have hS_nodup : (ds.map (fun d => D + d)).Nodup :=
    hnodup.map (fun _ _ h => by omega)
  have hS_card : S.card = totalLen chunks := by
    rw [List.toFinset_card_of_nodup hS_nodup, List.length_map, flattenOffsets_length]
  refine ⟨m, hm_pos, ?_⟩
  apply not_hasTuple_of_hall (S := S) (H := H)
  · intro k hk
    rcases List.mem_map.mp (List.mem_toFinset.mp hk) with ⟨d, _, rfl⟩
    omega
  · intro k hk
    rcases List.mem_map.mp (List.mem_toFinset.mp hk) with ⟨d, hd, rfl⟩
    have := (hmem d hd).2.1
    omega
  · omega
  · intro k hk a ha1 ha2 hka
    rcases List.mem_map.mp (List.mem_toFinset.mp hk) with ⟨d, hd, rfl⟩
    have hd_lt := (hmem d hd).2.1
    have hcong : D + d ∣ m + (D - xShift d) :=
      hm_dvd (D + d, D - xShift d) (List.mem_map.mpr ⟨d, hd, rfl⟩)
    exact hH_cover d m hd_lt hcong a ha1 ha2 hka

end Erdos711
