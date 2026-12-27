import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Structural Lemmas for Erdős Problem #711

Provides:
- Verbatim `HasDivisibleDistinctTuple` and `IsMinimalIntervalLength` matching
  `FormalConjectures/ErdosProblems/711.lean`.
- Monotonicity in `n` and `L`, and the minimal-length consequence.
- The 2x halving/doubling reduction and universal doubling induction `extend_linear_bound`.
- The 3-hit impossibility barrier `four_hits_of_ge_four_mul_succ`: whenever `L ≥ 4(n+1)`,
  every modulus `1 ≤ k ≤ n` has at least 4 distinct multiples strictly inside `(m, m + L)`.
- Hall-deficiency soundness `not_hasTuple_of_hall`.
- Pairwise-compatible Chinese Remainder Theorem `exists_pos_crt`.
-/

namespace Erdos711

/-- There are distinct $a_1,\ldots,a_n$ in the open interval $(m,m+L)$ such that
$i \mid a_i$ for every $1 \leq i \leq n$. -/
def HasDivisibleDistinctTuple (n m L : ℕ) : Prop :=
  ∃ a : Fin n → ℕ,
    Function.Injective a ∧
      ∀ i : Fin n, m < a i ∧ a i < m + L ∧ (i.val + 1) ∣ a i

/-- $L$ is the minimal interval length for the parameters $(n,m)$. -/
def IsMinimalIntervalLength (n m L : ℕ) : Prop :=
  HasDivisibleDistinctTuple n m L ∧
    ∀ L', HasDivisibleDistinctTuple n m L' → L ≤ L'

/-- Monotonicity of `HasDivisibleDistinctTuple` in `n`. -/
theorem hasTuple_mono_n {n₁ n₂ m L : ℕ} (h : n₁ ≤ n₂)
    (ht : HasDivisibleDistinctTuple n₂ m L) : HasDivisibleDistinctTuple n₁ m L := by
  rcases ht with ⟨a, hinj, hprop⟩
  refine ⟨fun i => a ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩, ?_, ?_⟩
  · intro i j hij
    have hval := congrArg Fin.val (hinj hij)
    exact Fin.ext hval
  · intro i
    exact hprop ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩

/-- Contrapositive monotonicity in `n`. -/
theorem not_hasTuple_mono_n {n₁ n₂ m L : ℕ} (h : n₁ ≤ n₂)
    (hn : ¬ HasDivisibleDistinctTuple n₁ m L) : ¬ HasDivisibleDistinctTuple n₂ m L :=
  fun ht => hn (hasTuple_mono_n h ht)

/-- Monotonicity of `HasDivisibleDistinctTuple` in `L`. -/
theorem hasTuple_mono_L {n m L₁ L₂ : ℕ} (h : L₁ ≤ L₂)
    (ht : HasDivisibleDistinctTuple n m L₁) : HasDivisibleDistinctTuple n m L₂ := by
  rcases ht with ⟨a, hinj, hprop⟩
  refine ⟨a, hinj, fun i => ?_⟩
  rcases hprop i with ⟨h1, h2, h3⟩
  exact ⟨h1, Nat.lt_of_lt_of_le h2 (Nat.add_le_add_left h m), h3⟩

/-- If no divisible distinct tuple fits in `(m, m + L₀)`, then the minimal interval length
strictly exceeds `L₀` (hence `L₀ + 1 ≤ L`). -/
theorem lt_of_not_hasTuple_of_minimal {n m L₀ L : ℕ}
    (hn : ¬ HasDivisibleDistinctTuple n m L₀)
    (hmin : IsMinimalIntervalLength n m L) : L₀ < L := by
  by_contra hle
  have hL : L ≤ L₀ := Nat.le_of_not_lt hle
  exact hn (hasTuple_mono_L hL hmin.1)

/-- Doubling/halving reduction: if `(m, m + L)` fails for `n`, then `(2m, 2m + 2L)` fails
for every `N ≥ 2n` (by restricting a putative tuple for `N` to the even moduli `2, 4, ..., 2n`). -/
theorem not_hasTuple_double {n m L N : ℕ} (hN : 2 * n ≤ N)
    (hn : ¬ HasDivisibleDistinctTuple n m L) :
    ¬ HasDivisibleDistinctTuple N (2 * m) (2 * L) := by
  intro ⟨a, hinj, hprop⟩
  apply hn
  have h2dvd : ∀ i : Fin n, 2 ∣ a ⟨2 * i.val + 1, by omega⟩ := by
    intro i
    have hd := (hprop ⟨2 * i.val + 1, by omega⟩).2.2
    have h2 : 2 ∣ (2 * i.val + 1 + 1) := ⟨i.val + 1, by omega⟩
    exact Nat.dvd_trans h2 hd
  refine ⟨fun i => a ⟨2 * i.val + 1, by omega⟩ / 2, ?_, ?_⟩
  · intro i j hij
    dsimp only at hij
    have hi2 := Nat.mul_div_cancel' (h2dvd i)
    have hj2 := Nat.mul_div_cancel' (h2dvd j)
    have heq : a ⟨2 * i.val + 1, by omega⟩ = a ⟨2 * j.val + 1, by omega⟩ := by omega
    have hval : 2 * i.val + 1 = 2 * j.val + 1 := congrArg Fin.val (hinj heq)
    exact Fin.ext (by omega)
  · intro i
    dsimp only
    rcases hprop ⟨2 * i.val + 1, by omega⟩ with ⟨h1, h2, h3⟩
    have hi2 := Nat.mul_div_cancel' (h2dvd i)
    refine ⟨by omega, by omega, ?_⟩
    rcases h3 with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hmul : 2 * (a ⟨2 * i.val + 1, by omega⟩ / 2) = 2 * ((i.val + 1) * q) := by
      rw [hi2]
      linarith
    omega

/-- Universal doubling induction: covering the finite base range `[N₀, 2*N₀ - 1]` with
`c * (n + 1) ≤ d * L` extends automatically to all `n ≥ N₀`. -/
theorem extend_linear_bound {c d N₀ : ℕ} (hN₀ : 1 ≤ N₀)
    (hbase : ∀ n, N₀ ≤ n → n < 2 * N₀ →
      ∃ m L : ℕ, 0 < m ∧ c * (n + 1) ≤ d * L ∧ ¬ HasDivisibleDistinctTuple n m L) :
    ∀ n, N₀ ≤ n →
      ∃ m L : ℕ, 0 < m ∧ c * (n + 1) ≤ d * L ∧ ¬ HasDivisibleDistinctTuple n m L := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hlt : n < 2 * N₀
    · exact hbase n hn hlt
    · have hge : 2 * N₀ ≤ n := Nat.le_of_not_lt hlt
      have hhalf_ge : N₀ ≤ n / 2 := by omega
      have hhalf_lt : n / 2 < n := by omega
      rcases ih (n / 2) hhalf_lt hhalf_ge with ⟨m', L', hm', hbound', hfail'⟩
      refine ⟨2 * m', 2 * L', by omega, ?_, ?_⟩
      · have h2 : n + 1 ≤ 2 * (n / 2 + 1) := by omega
        calc c * (n + 1) ≤ c * (2 * (n / 2 + 1)) := Nat.mul_le_mul_left c h2
          _ = 2 * (c * (n / 2 + 1)) := by ring
          _ ≤ 2 * (d * L') := Nat.mul_le_mul_left 2 hbound'
          _ = d * (2 * L') := by ring
      · exact not_hasTuple_double (by omega) hfail'

/-- **Theorem 1 (3-Hit Impossibility Barrier):**
Whenever `L ≥ 4(n + 1)`, every modulus `1 ≤ k ≤ n` has at least 4 distinct multiples
strictly inside `(m, m + L)`. Consequently, no 3-hit Hall obstruction (where every chosen
modulus has at most 3 multiples in `(m, m + L)`) can ever reach `L ≥ 4(n + 1)`. -/
theorem four_hits_of_ge_four_mul_succ {n m L k : ℕ}
    (hL : 4 * (n + 1) ≤ L) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∃ f : Fin 4 → ℕ, Function.Injective f ∧
      ∀ j : Fin 4, m < f j ∧ f j < m + L ∧ k ∣ f j := by
  let q := m / k + 1
  refine ⟨fun j => (q + j.val) * k, ?_, ?_⟩
  · intro i j hij
    have hmul : q + i.val = q + j.val := Nat.eq_of_mul_eq_mul_right (by omega) hij
    exact Fin.ext (by omega)
  · intro j
    have hmod : m = k * (m / k) + m % k := (Nat.div_add_mod m k).symm
    have hrem : m % k < k := Nat.mod_lt m (by omega)
    have hqk_gt : m < q * k := by
      dsimp [q]
      nlinarith
    have hqk_le : q * k ≤ m + k := by
      dsimp [q]
      have hmul : (m / k + 1) * k = k * (m / k) + k := by ring
      omega
    have hj_le : j.val ≤ 3 := by omega
    refine ⟨?_, ?_, ⟨q + j.val, by ring⟩⟩
    · nlinarith
    · nlinarith

/-- Hall-deficiency soundness: if a subset `S ⊆ {1, ..., n}` has all multiples of all `k ∈ S`
inside `(m, m + L)` landing in a finite set `H` with `H.card < S.card`, then no divisible
distinct tuple exists in `(m, m + L)`. -/
theorem not_hasTuple_of_hall {n m L : ℕ} {S H : Finset ℕ}
    (hS_pos : ∀ k ∈ S, 1 ≤ k)
    (hS_le : ∀ k ∈ S, k ≤ n)
    (hcard : H.card < S.card)
    (hcover : ∀ k ∈ S, ∀ a, m < a → a < m + L → k ∣ a → a - m ∈ H) :
    ¬ HasDivisibleDistinctTuple n m L := by
  intro ⟨a, hinj, hprop⟩
  let g : ℕ → ℕ := fun k =>
    if hk : 1 ≤ k ∧ k ≤ n then a ⟨k - 1, by omega⟩ - m else 0
  have hmaps : Set.MapsTo g S H := by
    intro k hk
    have h1 := hS_pos k hk
    have h2 := hS_le k hk
    dsimp [g]
    rw [dite_eq_left]
    swap
    · exact ⟨h1, h2⟩
    rcases hprop ⟨k - 1, by omega⟩ with ⟨ha1, ha2, ha3⟩
    have hk_eq : k - 1 + 1 = k := by omega
    rw [hk_eq] at ha3
    exact hcover k hk _ ha1 ha2 ha3
  have hinjOn : Set.InjOn g S := by
    intro k₁ hk₁ k₂ hk₂ heq
    have h1a := hS_pos k₁ hk₁; have h1b := hS_le k₁ hk₁
    have h2a := hS_pos k₂ hk₂; have h2b := hS_le k₂ hk₂
    dsimp [g] at heq
    simp only [h1a, h1b, h2a, h2b, and_self, ↓reduceDIte] at heq
    have hm1 := (hprop ⟨k₁ - 1, by omega⟩).1
    have hm2 := (hprop ⟨k₂ - 1, by omega⟩).1
    have ha_eq : a ⟨k₁ - 1, by omega⟩ = a ⟨k₂ - 1, by omega⟩ := by omega
    have hidx : k₁ - 1 = k₂ - 1 := congrArg Fin.val (hinj ha_eq)
    omega
  have hle : S.card ≤ H.card := Finset.card_le_card_of_injOn g hmaps hinjOn
  omega

/-- Coprime natural divisors multiply in `ℤ`. -/
theorem int_mul_dvd_of_coprime {a b : ℕ} {z : ℤ} (hcop : Nat.Coprime a b)
    (ha : (a : ℤ) ∣ z) (hb : (b : ℤ) ∣ z) : ((a * b : ℕ) : ℤ) ∣ z := by
  rcases ha with ⟨u, hu⟩
  rcases hb with ⟨v, hv⟩
  have hbez : (1 : ℤ) = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b := by
    have h := Nat.gcd_eq_gcd_ab a b
    rw [hcop] at h
    exact_mod_cast h
  refine ⟨Nat.gcdA a b * v + Nat.gcdB a b * u, ?_⟩
  push_cast
  calc z = z * 1 := (mul_one z).symm
    _ = z * ((a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b) := by rw [← hbez]
    _ = (a : ℤ) * Nat.gcdA a b * z + (b : ℤ) * Nat.gcdB a b * z := by ring
    _ = (a : ℤ) * Nat.gcdA a b * ((b : ℤ) * v) + (b : ℤ) * Nat.gcdB a b * ((a : ℤ) * u) := by
      rw [← hu, ← hv]
    _ = (a : ℤ) * (b : ℤ) * (Nat.gcdA a b * v + Nat.gcdB a b * u) := by ring

/-- Divisibility of an integer `z` by a positive natural `g` reduces to prime-power divisors of `g`. -/
theorem int_dvd_of_prime_pow_dvd {g : ℕ} {z : ℤ} (hg : 1 ≤ g)
    (hpp : ∀ p e : ℕ, Nat.Prime p → p ^ e ∣ g → (p ^ e : ℤ) ∣ z) :
    (g : ℤ) ∣ z := by
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    by_cases hg1 : g = 1
    · subst hg1; simp
    · let p := g.minFac
      have hp : Nat.Prime p := Nat.minFac_prime hg1
      let e := g.factorization p
      have he_pos : 0 < e :=
        Nat.Prime.factorization_pos_of_dvd hp (by omega) (Nat.minFac_dvd g)
      have hpe_dvd : p ^ e ∣ g := Nat.ordProj_dvd g p
      let g' := g / p ^ e
      have hg_eq : p ^ e * g' = g := Nat.mul_div_cancel' hpe_dvd
      have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
      have hg'_pos : 1 ≤ g' := Nat.div_pos (Nat.le_of_dvd (by omega) hpe_dvd) (by positivity)
      have hg'_lt : g' < g := by nlinarith
      have hcop : Nat.Coprime (p ^ e) g' :=
        (Nat.coprime_ordCompl hp (by omega : g ≠ 0)).pow_left e
      have h1 : ((p ^ e : ℕ) : ℤ) ∣ z := by exact_mod_cast hpp p e hp hpe_dvd
      have h2 : (g' : ℤ) ∣ z :=
        ih g' hg'_lt hg'_pos (fun q f hq hqf =>
          hpp q f hq (dvd_trans hqf ⟨p ^ e, by linarith⟩))
      have hmul := int_mul_dvd_of_coprime hcop h1 h2
      rwa [hg_eq] at hmul

/-- Two-congruence generalized CRT in `ℤ`: if `gcd(M, k) ∣ (a - b)`, there exists `x : ℤ`
with `M ∣ (x - a)` and `k ∣ (x - b)`. -/
theorem int_crt_two {M k : ℕ} (a b : ℤ)
    (hcompat : (Nat.gcd M k : ℤ) ∣ a - b) :
    ∃ x : ℤ, (M : ℤ) ∣ x - a ∧ (k : ℤ) ∣ x - b := by
  rcases hcompat with ⟨t, ht⟩
  let x : ℤ := a - (M : ℤ) * (Nat.gcdA M k * t)
  refine ⟨x, ⟨-(Nat.gcdA M k * t), by dsimp [x]; ring⟩, ?_⟩
  have hbez : (Nat.gcd M k : ℤ) = (M : ℤ) * Nat.gcdA M k + (k : ℤ) * Nat.gcdB M k :=
    Nat.gcd_eq_gcd_ab M k
  refine ⟨Nat.gcdB M k * t, ?_⟩
  dsimp [x]
  have : a - b = ((M : ℤ) * Nat.gcdA M k + (k : ℤ) * Nat.gcdB M k) * t := by
    rw [← hbez]; exact ht
  linarith

/-- List-level pairwise-compatible CRT yielding a strictly positive natural solution `m > 0`
to `k ∣ (m + r)` for all `(k, r) ∈ congs`. -/
theorem exists_int_crt : ∀ (congs : List (ℕ × ℕ)),
    (∀ p₁ ∈ congs, ∀ p₂ ∈ congs, (Nat.gcd p₁.1 p₂.1 : ℤ) ∣ (p₁.2 : ℤ) - (p₂.2 : ℤ)) →
    ∃ x : ℤ, ∀ p ∈ congs, (p.1 : ℤ) ∣ x + (p.2 : ℤ)
  | [], _ => ⟨0, fun _ h => by simp at h⟩
  | (k, r) :: rest, hcompat => by
    have hcompat_rest : ∀ p₁ ∈ rest, ∀ p₂ ∈ rest,
        (Nat.gcd p₁.1 p₂.1 : ℤ) ∣ (p₁.2 : ℤ) - (p₂.2 : ℤ) :=
      fun p₁ h₁ p₂ h₂ => hcompat p₁ (List.mem_cons_of_mem _ h₁) p₂ (List.mem_cons_of_mem _ h₂)
    rcases exists_int_crt rest hcompat_rest with ⟨x₀, hx₀⟩
    -- Let M = lcm of all moduli in rest
    let M := rest.foldl (fun acc p => Nat.lcm acc p.1) 1
    have hM_dvd : ∀ p ∈ rest, p.1 ∣ M := by
      have aux : ∀ (acc : ℕ) (l : List (ℕ × ℕ)),
          acc ∣ l.foldl (fun a p => Nat.lcm a p.1) acc ∧
          ∀ p ∈ l, p.1 ∣ l.foldl (fun a p => Nat.lcm a p.1) acc := by
        intro acc l
        induction l generalizing acc with
        | nil => exact ⟨dvd_refl _, fun _ h => by simp at h⟩
        | cons hd tl ih =>
          simp only [List.foldl_cons]
          rcases ih (Nat.lcm acc hd.1) with ⟨h1, h2⟩
          refine ⟨dvd_trans (Nat.dvd_lcm_left _ _) h1, ?_⟩
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact dvd_trans (Nat.dvd_lcm_right _ _) h1
          · exact h2 p hp'
      exact (aux 1 rest).2
    -- Prove gcd(M, k) ∣ (x₀ - (-r)) = x₀ + r via prime-power divisors of gcd(M, k)
    have hdiv_all : ∀ g : ℕ, 1 ≤ g →
        (∀ p e : ℕ, Nat.Prime p → p ^ e ∣ g → (p ^ e : ℤ) ∣ x₀ + (r : ℤ)) →
        (g : ℤ) ∣ x₀ + (r : ℤ) := fun _ hg hpp => int_dvd_of_prime_pow_dvd hg hpp
    -- Wait: what if M = 0 or k = 0? Handle gcd(M, k) = 0 vs >= 1!
    by_cases hgcd0 : Nat.gcd M k = 0
    · -- Both M = 0 and k = 0
      have hk0 : k = 0 := (Nat.gcd_eq_zero_iff.mp hgcd0).2
      have hM0 : M = 0 := (Nat.gcd_eq_zero_iff.mp hgcd0).1
      -- If k = 0 and M = 0, then some p ∈ rest has p.1 = 0, so gcd(0, 0) ∣ r - p.2 => r = p.2
      -- and x₀ + p.2 = 0 => x₀ + r = 0
      have hzero_mem : ∃ p ∈ rest, p.1 = 0 := by
        have aux : ∀ (acc : ℕ) (l : List (ℕ × ℕ)),
            l.foldl (fun a p => Nat.lcm a p.1) acc = 0 → acc = 0 ∨ ∃ p ∈ l, p.1 = 0 := by
          intro acc l
          induction l generalizing acc with
          | nil => intro h; left; exact h
          | cons hd tl ih =>
            simp only [List.foldl_cons]
            intro h
            rcases ih _ h with h1 | ⟨p, hp, hp0⟩
            · rcases Nat.lcm_eq_zero_iff.mp h1 with rfl | hhd0
              · left; rfl
              · right; exact ⟨hd, List.mem_cons_self .., hhd0⟩
            · right; exact ⟨p, List.mem_cons_of_mem _ hp, hp0⟩
        rcases aux 1 rest hM0 with h1 | h2
        · omega
        · exact h2
      rcases hzero_mem with ⟨p, hp, hp0⟩
      have hc := hcompat (k, r) (List.mem_cons_self ..) p (List.mem_cons_of_mem _ hp)
      rw [hk0, hp0, Nat.gcd_zero_left, Nat.cast_zero, zero_dvd_iff] at hc
      have hx0p := hx₀ p hp
      rw [hp0, Nat.cast_zero, zero_dvd_iff] at hx0p
      refine ⟨x₀, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · rw [hk0, Nat.cast_zero, zero_dvd_iff]; linarith
      · exact hx₀ q hq'
    · have hgcd_pos : 1 ≤ Nat.gcd M k := Nat.pos_of_ne_zero hgcd0
      have hcompat_Mk : (Nat.gcd M k : ℤ) ∣ x₀ - (-(r : ℤ)) := by
        have hsub : x₀ - (-(r : ℤ)) = x₀ + (r : ℤ) := by ring
        rw [hsub]
        apply hdiv_all (Nat.gcd M k) hgcd_pos
        intro p e hp hpe
        have hpe_M : p ^ e ∣ M := dvd_trans hpe (Nat.gcd_dvd_left M k)
        have hpe_k : p ^ e ∣ k := dvd_trans hpe (Nat.gcd_dvd_right M k)
        by_cases he0 : e = 0
        · rw [he0, pow_zero]; exact one_dvd _
        · have hex' : ∃ q ∈ rest, p ^ e ∣ q.1 := by
            have aux : ∀ (acc : ℕ) (l : List (ℕ × ℕ)),
                p ^ e ∣ l.foldl (fun a q => Nat.lcm a q.1) acc →
                p ^ e ∣ acc ∨ ∃ q ∈ l, p ^ e ∣ q.1 := by
              intro acc l
              induction l generalizing acc with
              | nil => intro h; left; exact h
              | cons hd tl ih =>
                simp only [List.foldl_cons]
                intro h
                rcases ih _ h with h1 | ⟨q, hq, hqd⟩
                · by_cases hacc0 : acc = 0
                  · left; rw [hacc0]; exact dvd_zero _
                  · by_cases hhd0 : hd.1 = 0
                    · right; exact ⟨hd, List.mem_cons_self .., by rw [hhd0]; exact dvd_zero _⟩
                    · have hlcm0 : Nat.lcm acc hd.1 ≠ 0 := Nat.lcm_ne_zero hacc0 hhd0
                      have hle := (hp.pow_dvd_iff_le_factorization hlcm0).mp h1
                      rw [Nat.factorization_lcm hacc0 hhd0] at hle
                      simp only [Finsupp.sup_apply] at hle
                      rcases le_max_iff.mp hle with hle1 | hle2
                      · left; exact (hp.pow_dvd_iff_le_factorization hacc0).mpr hle1
                      · right; exact ⟨hd, List.mem_cons_self .., (hp.pow_dvd_iff_le_factorization hhd0).mpr hle2⟩
                · right; exact ⟨q, List.mem_cons_of_mem _ hq, hqd⟩
            rcases aux 1 rest hpe_M with h1 | h2
            · have hp1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
              have hle1 : p ^ e ≤ 1 := Nat.le_of_dvd (by omega) h1
              omega
            · exact h2
          rcases hex' with ⟨q, hq, hpe_q⟩
          have hpe_gcd : p ^ e ∣ Nat.gcd k q.1 := Nat.dvd_gcd hpe_k hpe_q
          have h1 : (p ^ e : ℤ) ∣ (r : ℤ) - (q.2 : ℤ) :=
            dvd_trans (Int.ofNat_dvd.mpr hpe_gcd)
              (hcompat (k, r) (List.mem_cons_self ..) q (List.mem_cons_of_mem _ hq))
          have h2 : (p ^ e : ℤ) ∣ x₀ + (q.2 : ℤ) :=
            dvd_trans (Int.ofNat_dvd.mpr hpe_q) (hx₀ q hq)
          have hsum : x₀ + (r : ℤ) = (x₀ + (q.2 : ℤ)) + ((r : ℤ) - (q.2 : ℤ)) := by ring
          rw [hsum]
          exact dvd_add h2 h1
      rcases int_crt_two x₀ (-(r : ℤ)) hcompat_Mk with ⟨x, hxM, hxk⟩
      refine ⟨x, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · simpa [sub_neg_eq_add] using hxk
      · have hqM : (q.1 : ℤ) ∣ (M : ℤ) := Int.ofNat_dvd.mpr (hM_dvd q hq')
        have h1 : (q.1 : ℤ) ∣ x - x₀ := dvd_trans hqM hxM
        have h2 : (q.1 : ℤ) ∣ x₀ + (q.2 : ℤ) := hx₀ q hq'
        have hsum : x + (q.2 : ℤ) = (x - x₀) + (x₀ + (q.2 : ℤ)) := by ring
        rw [hsum]
        exact dvd_add h1 h2

/-- Positive natural CRT solution `m > 0` for any pairwise-compatible list of congruences
with positive moduli. -/
theorem exists_pos_crt (congs : List (ℕ × ℕ))
    (hpos : ∀ p ∈ congs, 0 < p.1)
    (hcompat : ∀ p₁ ∈ congs, ∀ p₂ ∈ congs, (Nat.gcd p₁.1 p₂.1 : ℤ) ∣ (p₁.2 : ℤ) - (p₂.2 : ℤ)) :
    ∃ m : ℕ, 0 < m ∧ ∀ p ∈ congs, p.1 ∣ (m + p.2) := by
  rcases exists_int_crt congs hcompat with ⟨x, hx⟩
  let P := congs.foldl (fun acc p => acc * p.1) 1
  have hP_pos_dvd : 0 < P ∧ ∀ p ∈ congs, p.1 ∣ P := by
    have aux : ∀ (acc : ℕ) (l : List (ℕ × ℕ)),
        0 < acc → (∀ p ∈ l, 0 < p.1) →
        0 < l.foldl (fun a p => a * p.1) acc ∧
        acc ∣ l.foldl (fun a p => a * p.1) acc ∧
        ∀ p ∈ l, p.1 ∣ l.foldl (fun a p => a * p.1) acc := by
      intro acc l
      induction l generalizing acc with
      | nil => intro ha _; exact ⟨ha, dvd_refl _, fun _ h => by simp at h⟩
      | cons hd tl ih =>
        intro ha hpl
        simp only [List.foldl_cons]
        have hhd := hpl hd (List.mem_cons_self ..)
        rcases ih (acc * hd.1) (Nat.mul_pos ha hhd) (fun p hp => hpl p (List.mem_cons_of_mem _ hp)) with ⟨h1, h2, h3⟩
        refine ⟨h1, dvd_trans (dvd_mul_right _ _) h2, ?_⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact dvd_trans (dvd_mul_left _ _) h2
        · exact h3 p hp'
    rcases aux 1 congs (by omega) hpos with ⟨h1, _, h3⟩
    exact ⟨h1, h3⟩
  let shift : ℕ := x.natAbs + 1
  have hm_posZ : 0 < x + (shift : ℤ) * (P : ℤ) := by
    have hP1 : (1 : ℤ) ≤ (P : ℤ) := by exact_mod_cast hP_pos_dvd.1
    have hx_lb : -((x.natAbs : ℤ)) ≤ x := by omega
    have hsh : (shift : ℤ) = (x.natAbs : ℤ) + 1 := Nat.cast_add x.natAbs 1
    nlinarith
  let m : ℕ := (x + (shift : ℤ) * (P : ℤ)).toNat
  have hm_cast : (m : ℤ) = x + (shift : ℤ) * (P : ℤ) := Int.toNat_of_nonneg (by omega)
  refine ⟨m, by omega, ?_⟩
  intro p hp
  have hd1 : (p.1 : ℤ) ∣ x + (p.2 : ℤ) := hx p hp
  have hd2 : (p.1 : ℤ) ∣ (shift : ℤ) * (P : ℤ) :=
    dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (hP_pos_dvd.2 p hp)) _
  have hd : (p.1 : ℤ) ∣ (m + p.2 : ℕ) := by
    push_cast
    rw [hm_cast]
    have : x + (shift : ℤ) * (P : ℤ) + (p.2 : ℤ) = (x + (p.2 : ℤ)) + (shift : ℤ) * (P : ℤ) := by ring
    rw [this]
    exact dvd_add hd1 hd2
  exact Int.ofNat_dvd.mp hd

end Erdos711
