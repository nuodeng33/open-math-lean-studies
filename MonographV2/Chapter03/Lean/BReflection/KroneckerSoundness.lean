module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination

/-! Exact zero-axiom Kronecker substitution soundness engine for univariate,
homogeneous 3-variable, and general multivariate polynomial certificates over
`ℤ`, `ℚ`, characteristic-zero fields, and `ZMod p`. -/
@[expose] public section
namespace MultiplicationBudget.BReflection.Kronecker
open Polynomial
open scoped BigOperators

/-! ### 1. Exact Base-`B` Coefficient Extraction on `Polynomial ℕ` -/

lemma sum_lt_pow_of_sum_lt {B n : ℕ} (P : Polynomial ℕ) (hB : P.eval 1 < B) :
    (∑ i ∈ P.support.filter (· < n), P.coeff i * B ^ i) < B ^ n := by
  have hB_pos : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hB
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
    have h1 : (∑ i ∈ P.support.filter (· < m + 1), P.coeff i * B ^ i) ≤
        ∑ i ∈ P.support.filter (· < m + 1), P.coeff i * B ^ m := by
      apply Finset.sum_le_sum
      intro i hi
      have hi_lt : i < m + 1 := (Finset.mem_filter.mp hi).2
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB_pos (Nat.lt_succ_iff.mp hi_lt))
    have h2 : (∑ i ∈ P.support.filter (· < m + 1), P.coeff i * B ^ m) =
        (∑ i ∈ P.support.filter (· < m + 1), P.coeff i) * B ^ m := by
      rw [Finset.sum_mul]
    have h3 : (∑ i ∈ P.support.filter (· < m + 1), P.coeff i) ≤ P.eval 1 := by
      rw [Polynomial.eval_eq_sum_range]
      have hsub : P.support.filter (· < m + 1) ⊆ Finset.range (P.natDegree + 1) := by
        intro i hi
        exact Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i (Finset.mem_filter.mp hi).1))
      calc ∑ i ∈ P.support.filter (· < m + 1), P.coeff i
          = ∑ i ∈ P.support.filter (· < m + 1), P.coeff i * 1 ^ i := by simp
        _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * 1 ^ i :=
            Finset.sum_le_sum_of_subset hsub
    calc (∑ i ∈ P.support.filter (· < m + 1), P.coeff i * B ^ i)
        ≤ (∑ i ∈ P.support.filter (· < m + 1), P.coeff i) * B ^ m := h1.trans (le_of_eq h2)
      _ ≤ P.eval 1 * B ^ m := Nat.mul_le_mul_right _ h3
      _ < B * B ^ m := Nat.mul_lt_mul_of_pos_right hB (Nat.pow_pos hB_pos)
      _ = B ^ (m + 1) := by rw [pow_succ']

lemma coeff_le_eval_one (P : Polynomial ℕ) (n : ℕ) : P.coeff n ≤ P.eval 1 := by
  by_cases hn : n ∈ P.support
  · rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    calc P.coeff n = P.coeff n * 1 ^ n := by simp
      _ ≤ ∑ i ∈ P.support, P.coeff i * 1 ^ i :=
          Finset.single_le_sum (f := fun i => P.coeff i * 1 ^ i) (fun _ _ => Nat.zero_le _) hn
  · rw [Polynomial.notMem_support_iff.mp hn]
    exact Nat.zero_le _

/-- Closed-form coefficient extraction: whenever `P.eval 1 < B`, the `n`-th base-`B`
digit of `P.eval B` equals `P.coeff n` for every `n : ℕ` (with no degree bound required). -/
theorem poly_nat_coeff_eq_div_mod {B : ℕ} (P : Polynomial ℕ) (hB : P.eval 1 < B) (n : ℕ) :
    (P.eval B / B ^ n) % B = P.coeff n := by
  have hB_pos : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hB
  let low := ∑ i ∈ P.support.filter (· < n), P.coeff i * B ^ i
  let high := ∑ i ∈ P.support.filter (fun i => n < i), P.coeff i * B ^ (i - (n + 1))
  have hsplit : P.eval B = low + B ^ n * (P.coeff n + B * high) := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    have hpart : P.support =
        (P.support.filter (· < n) ∪ P.support.filter (· = n)) ∪
          P.support.filter (fun i => n < i) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hi
        rcases lt_trichotomy i n with hlt | rfl | hgt
        · exact Or.inl (Or.inl ⟨hi, hlt⟩)
        · exact Or.inl (Or.inr ⟨hi, rfl⟩)
        · exact Or.inr ⟨hi, hgt⟩
      · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
    have hdisj1 : Disjoint (P.support.filter (· < n)) (P.support.filter (· = n)) := by
      rw [Finset.disjoint_filter]
      intro i _ hlt heq; omega
    have hdisj2 : Disjoint (P.support.filter (· < n) ∪ P.support.filter (· = n))
        (P.support.filter (fun i => n < i)) := by
      rw [Finset.disjoint_iff_ne]
      intro a ha b hb
      simp only [Finset.mem_union, Finset.mem_filter] at ha hb
      rcases ha with ⟨_, hlt⟩ | ⟨_, heq⟩ <;> omega
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    have hmid : (∑ i ∈ P.support.filter (· = n), P.coeff i * B ^ i) = P.coeff n * B ^ n := by
      by_cases hn : n ∈ P.support
      · have hf : P.support.filter (· = n) = {n} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hn, h⟩⟩
        rw [hf, Finset.sum_singleton]
      · have hf : P.support.filter (· = n) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨hi, rfl⟩; exact hn hi
        rw [hf, Finset.sum_empty, Polynomial.notMem_support_iff.mp hn, zero_mul]
    have hhi : (∑ i ∈ P.support.filter (fun i => n < i), P.coeff i * B ^ i) =
        B ^ n * (B * high) := by
      dsimp [high]
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hgt : n < i := (Finset.mem_filter.mp hi).2
      have hpow : B ^ i = B ^ (n + 1 + (i - (n + 1))) := by
        congr 1; omega
      rw [hpow, pow_add, pow_succ]
      ring
    rw [hmid, hhi]
    dsimp [low]
    ring
  have hlow_lt : low < B ^ n := sum_lt_pow_of_sum_lt P hB
  rw [hsplit, mul_comm (B ^ n), Nat.add_mul_div_right _ _ (Nat.pow_pos hB_pos),
    Nat.div_eq_of_lt hlow_lt, zero_add, mul_comm B high, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (lt_of_le_of_lt (coeff_le_eval_one P n) hB)]

/-- Unconditional univariate Kronecker theorem on `ℕ[X]`: if `P(1) < B`, `Q(1) < B`,
and `P(B) = Q(B)`, then `P = Q`. -/
theorem poly_nat_eq_of_eval_eq {B : ℕ} {P Q : Polynomial ℕ}
    (hP : P.eval 1 < B) (hQ : Q.eval 1 < B) (heq : P.eval B = Q.eval B) :
    P = Q := by
  ext n
  rw [← poly_nat_coeff_eq_div_mod P hP n, ← poly_nat_coeff_eq_div_mod Q hQ n, heq]

/-! ### 2. Modular Digit Checker `modDigitsEq` for `(ZMod p)` Certificates -/

def modDigitsEq (B p : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, a, b => Nat.beq a 0 && Nat.beq b 0
  | fuel + 1, a, b =>
    if Nat.beq a 0 && Nat.beq b 0 then true
    else
      Nat.beq ((a % B) % p) ((b % B) % p) &&
        modDigitsEq B p fuel (a / B) (b / B)

lemma modDigitsEq_sound {B p : ℕ} (hB : 0 < B) :
    ∀ (fuel a b : ℕ), modDigitsEq B p fuel a b = true →
      ∀ n : ℕ, ((a / B ^ n) % B) % p = ((b / B ^ n) % B) % p
  | 0, a, b, h, n => by
    simp only [modDigitsEq, Bool.and_eq_true, Nat.beq_eq] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | fuel + 1, a, b, h, n => by
    unfold modDigitsEq at h
    cases hab0 : (Nat.beq a 0 && Nat.beq b 0)
    · rw [hab0] at h
      dsimp at h
      simp only [Bool.and_eq_true, Nat.beq_eq] at h
      rcases n with _ | n'
      · simpa using h.1
      · have ih := modDigitsEq_sound hB fuel (a / B) (b / B) h.2 n'
        simpa only [Nat.div_div_eq_div_mul, ← pow_succ'] using ih
    · simp only [Bool.and_eq_true, Nat.beq_eq] at hab0
      rcases hab0 with ⟨rfl, rfl⟩
      simp

theorem poly_mod_eq_of_modDigitsEq {B p fuel : ℕ} {P Q : Polynomial ℕ}
    (hP : P.eval 1 < B) (hQ : Q.eval 1 < B)
    (hm : modDigitsEq B p fuel (P.eval B) (Q.eval B) = true) :
    P.map (Nat.castRingHom (ZMod p)) = Q.map (Nat.castRingHom (ZMod p)) := by
  have hB_pos : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hP
  ext n
  simp only [Polynomial.coeff_map, Nat.coe_castRingHom]
  have hdig := modDigitsEq_sound hB_pos fuel (P.eval B) (Q.eval B) hm n
  rw [poly_nat_coeff_eq_div_mod P hP n, poly_nat_coeff_eq_div_mod Q hQ n] at hdig
  rw [ZMod.natCast_eq_natCast_iff]
  exact hdig

/-! ### 3. Fast Sorted Sparse List Evaluator to `Polynomial ℕ` -/

noncomputable def toUniFlat : List (ℕ × ℕ) → Polynomial ℕ
  | [] => 0
  | (k, c) :: rest => Polynomial.monomial k c + toUniFlat rest

def evalOneFlat : List (ℕ × ℕ) → ℕ → ℕ
  | [], acc => acc
  | (_, c) :: rest, acc => evalOneFlat rest (acc + c)

lemma evalOneFlat_eq (L : List (ℕ × ℕ)) (acc : ℕ) :
    evalOneFlat L acc = acc + (toUniFlat L).eval 1 := by
  induction L generalizing acc with
  | nil => simp [evalOneFlat, toUniFlat]
  | cons hd tl ih =>
    rcases hd with ⟨k, c⟩
    simp only [evalOneFlat, toUniFlat, Polynomial.eval_add, Polynomial.eval_monomial,
      one_pow, mul_one]
    rw [ih (acc + c)]
    omega

lemma evalOneFlat_zero (L : List (ℕ × ℕ)) :
    evalOneFlat L 0 = (toUniFlat L).eval 1 := by
  simpa using evalOneFlat_eq L 0

def sortedFrom : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | prev, (k, _) :: rest => Nat.ble prev k && sortedFrom k rest

def evalKronAux (B : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ
  | [], _, _, acc => acc
  | (k, c) :: rest, prevK, curPow, acc =>
    let nextPow := Nat.mul curPow (Nat.pow B (Nat.sub k prevK))
    evalKronAux B rest k nextPow (Nat.add acc (Nat.mul c nextPow))

lemma evalKronAux_eq (B : ℕ) (L : List (ℕ × ℕ)) :
    ∀ (prevK acc : ℕ), sortedFrom prevK L = true →
      evalKronAux B L prevK (B ^ prevK) acc = acc + (toUniFlat L).eval B := by
  induction L with
  | nil =>
    intro prevK acc _
    simp [evalKronAux, toUniFlat]
  | cons hd tl ih =>
    rcases hd with ⟨k, c⟩
    intro prevK acc hsort
    simp only [sortedFrom, Bool.and_eq_true, Nat.ble_eq] at hsort
    rcases hsort with ⟨hle, hrest⟩
    have hpow : Nat.mul (B ^ prevK) (Nat.pow B (Nat.sub k prevK)) = B ^ k := by
      change B ^ prevK * B ^ (k - prevK) = B ^ k
      rw [← pow_add, Nat.add_sub_of_le hle]
    simp only [evalKronAux, hpow, toUniFlat, Polynomial.eval_add, Polynomial.eval_monomial]
    change evalKronAux B tl k (B ^ k) (acc + c * B ^ k) = acc + (c * B ^ k + (toUniFlat tl).eval B)
    rw [ih k (acc + c * B ^ k) hrest]
    ring

def evalKron (B : ℕ) (L : List (ℕ × ℕ)) : ℕ :=
  evalKronAux B L 0 1 0

lemma evalKron_eq (B : ℕ) (L : List (ℕ × ℕ)) (hsort : sortedFrom 0 L = true) :
    evalKron B L = (toUniFlat L).eval B := by
  unfold evalKron
  have h := evalKronAux_eq B L 0 0 hsort
  simpa using h

/-! ### 4. Homogeneous 3-Variable `(A, K, u)` Bridge (Radix 30, Degree 29) -/

def validHomKeys (d : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (k, _) :: rest =>
    Nat.ble (k / 30 + k % 30) d && validHomKeys d rest

def evalHomFlat {R : Type*} [CommSemiring R] (d : ℕ) (A K u : R) : List (ℕ × ℕ) → R
  | [] => 0
  | (k, c) :: rest =>
    (c : R) * A ^ (k / 30) * K ^ (k % 30) * u ^ (d - k / 30 - k % 30) +
      evalHomFlat d A K u rest

noncomputable def psi29 {R : Type*} [CommSemiring R] (A K u : R) (P : Polynomial ℕ) : R :=
  P.sum fun n c => (c : R) * A ^ (n / 30) * K ^ (n % 30) * u ^ (29 - n / 30 - n % 30)

lemma psi29_add {R : Type*} [CommSemiring R] (A K u : R) (P Q : Polynomial ℕ) :
    psi29 A K u (P + Q) = psi29 A K u P + psi29 A K u Q := by
  unfold psi29
  refine Polynomial.sum_add_index P Q _ (fun _ => by simp) (fun n b₁ b₂ => ?_)
  push_cast
  ring

lemma psi29_monomial {R : Type*} [CommSemiring R] (A K u : R) (n c : ℕ) :
    psi29 A K u (Polynomial.monomial n c) =
      (c : R) * A ^ (n / 30) * K ^ (n % 30) * u ^ (29 - n / 30 - n % 30) := by
  unfold psi29
  rw [Polynomial.sum_monomial_index]
  simp

lemma psi29_toUniFlat {R : Type*} [CommSemiring R] (A K u : R) (L : List (ℕ × ℕ)) :
    psi29 A K u (toUniFlat L) = evalHomFlat 29 A K u L := by
  induction L with
  | nil => simp [toUniFlat, evalHomFlat, psi29]
  | cons hd tl ih =>
    rcases hd with ⟨k, c⟩
    simp only [toUniFlat, evalHomFlat, psi29_add, psi29_monomial, ih]

lemma psi29_mul_toUniFlat {R : Type*} [CommSemiring R] (A K u : R)
    {d₁ d₂ : ℕ} (hd : d₁ + d₂ = 29)
    (L₁ L₂ : List (ℕ × ℕ))
    (hv₁ : validHomKeys d₁ L₁ = true) (hv₂ : validHomKeys d₂ L₂ = true) :
    psi29 A K u (toUniFlat L₁ * toUniFlat L₂) =
      evalHomFlat d₁ A K u L₁ * evalHomFlat d₂ A K u L₂ := by
  induction L₁ with
  | nil =>
    simp [toUniFlat, evalHomFlat, psi29]
  | cons hd₁ tl₁ ih₁ =>
    rcases hd₁ with ⟨k₁, c₁⟩
    simp only [validHomKeys, Bool.and_eq_true, Nat.ble_eq] at hv₁
    simp only [toUniFlat, add_mul, psi29_add, ih₁ hv₁.2, evalHomFlat]
    congr 1
    clear ih₁
    induction L₂ with
    | nil =>
      simp [toUniFlat, evalHomFlat, psi29]
    | cons hd₂ tl₂ ih₂ =>
      rcases hd₂ with ⟨k₂, c₂⟩
      simp only [validHomKeys, Bool.and_eq_true, Nat.ble_eq] at hv₂
      simp only [toUniFlat, mul_add, psi29_add, ih₂ hv₂.2, evalHomFlat,
        Polynomial.monomial_mul_monomial, psi29_monomial]
      congr 1
      have hdiv : (k₁ + k₂) / 30 = k₁ / 30 + k₂ / 30 := by omega
      have hmod : (k₁ + k₂) % 30 = k₁ % 30 + k₂ % 30 := by omega
      have hu : 29 - (k₁ / 30 + k₂ / 30) - (k₁ % 30 + k₂ % 30) =
          (d₁ - k₁ / 30 - k₁ % 30) + (d₂ - k₂ / 30 - k₂ % 30) := by omega
      rw [hdiv, hmod, hu, Nat.cast_mul, pow_add, pow_add, pow_add]
      ring

def validSortedHom (d : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  sortedFrom 0 L && validHomKeys d L

def checkHom29Arith (B : ℕ)
    (p7P p7N p11P p11N p13P p13N fP fN gP gN hP hN tP tN : List (ℕ × ℕ)) : Bool :=
  let lhs1 := evalOneFlat tN 0 +
    (evalOneFlat fP 0 * evalOneFlat p7P 0 + evalOneFlat fN 0 * evalOneFlat p7N 0) +
    (evalOneFlat gP 0 * evalOneFlat p11P 0 + evalOneFlat gN 0 * evalOneFlat p11N 0) +
    (evalOneFlat hP 0 * evalOneFlat p13P 0 + evalOneFlat hN 0 * evalOneFlat p13N 0)
  let rhs1 := evalOneFlat tP 0 +
    (evalOneFlat fP 0 * evalOneFlat p7N 0 + evalOneFlat fN 0 * evalOneFlat p7P 0) +
    (evalOneFlat gP 0 * evalOneFlat p11N 0 + evalOneFlat gN 0 * evalOneFlat p11P 0) +
    (evalOneFlat hP 0 * evalOneFlat p13N 0 + evalOneFlat hN 0 * evalOneFlat p13P 0)
  let p7p := evalKron B p7P; let p7n := evalKron B p7N
  let p11p := evalKron B p11P; let p11n := evalKron B p11N
  let p13p := evalKron B p13P; let p13n := evalKron B p13N
  let fp := evalKron B fP; let fn := evalKron B fN
  let gp := evalKron B gP; let gn := evalKron B gN
  let hp := evalKron B hP; let hn := evalKron B hN
  let lhsK := Nat.add
    (Nat.add (Nat.add (evalKron B tN) (Nat.add (Nat.mul fp p7p) (Nat.mul fn p7n)))
      (Nat.add (Nat.mul gp p11p) (Nat.mul gn p11n)))
    (Nat.add (Nat.mul hp p13p) (Nat.mul hn p13n))
  let rhsK := Nat.add
    (Nat.add (Nat.add (evalKron B tP) (Nat.add (Nat.mul fp p7n) (Nat.mul fn p7p)))
      (Nat.add (Nat.mul gp p11n) (Nat.mul gn p11p)))
    (Nat.add (Nat.mul hp p13n) (Nat.mul hn p13p))
  Nat.blt lhs1 B && Nat.blt rhs1 B && Nat.beq lhsK rhsK

theorem hom29_comb_sound {R : Type*} [CommRing R] (B : ℕ)
    (p7P p7N p11P p11N p13P p13N fP fN gP gN hP hN tP tN : List (ℕ × ℕ))
    (hp7P : validSortedHom 7 p7P = true) (hp7N : validSortedHom 7 p7N = true)
    (hp11P : validSortedHom 11 p11P = true) (hp11N : validSortedHom 11 p11N = true)
    (hp13P : validSortedHom 13 p13P = true) (hp13N : validSortedHom 13 p13N = true)
    (hfP : validSortedHom 22 fP = true) (hfN : validSortedHom 22 fN = true)
    (hgP : validSortedHom 18 gP = true) (hgN : validSortedHom 18 gN = true)
    (hhP : validSortedHom 16 hP = true) (hhN : validSortedHom 16 hN = true)
    (htP : sortedFrom 0 tP = true) (htN : sortedFrom 0 tN = true)
    (hcert : checkHom29Arith B p7P p7N p11P p11N p13P p13N fP fN gP gN hP hN tP tN = true)
    (A K u : R) :
    (evalHomFlat 22 A K u fP - evalHomFlat 22 A K u fN) *
      (evalHomFlat 7 A K u p7P - evalHomFlat 7 A K u p7N) +
    (evalHomFlat 18 A K u gP - evalHomFlat 18 A K u gN) *
      (evalHomFlat 11 A K u p11P - evalHomFlat 11 A K u p11N) +
    (evalHomFlat 16 A K u hP - evalHomFlat 16 A K u hN) *
      (evalHomFlat 13 A K u p13P - evalHomFlat 13 A K u p13N) =
    evalHomFlat 29 A K u tP - evalHomFlat 29 A K u tN := by
  simp only [validSortedHom, Bool.and_eq_true] at hp7P hp7N hp11P hp11N hp13P hp13N hfP hfN hgP hgN hhP hhN
  unfold checkHom29Arith at hcert
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hcert
  rcases hcert with ⟨⟨hl1, hr1⟩, hK⟩
  let L_uni : Polynomial ℕ :=
    toUniFlat tN +
    (toUniFlat fP * toUniFlat p7P + toUniFlat fN * toUniFlat p7N) +
    (toUniFlat gP * toUniFlat p11P + toUniFlat gN * toUniFlat p11N) +
    (toUniFlat hP * toUniFlat p13P + toUniFlat hN * toUniFlat p13N)
  let R_uni : Polynomial ℕ :=
    toUniFlat tP +
    (toUniFlat fP * toUniFlat p7N + toUniFlat fN * toUniFlat p7P) +
    (toUniFlat gP * toUniFlat p11N + toUniFlat gN * toUniFlat p11P) +
    (toUniFlat hP * toUniFlat p13N + toUniFlat hN * toUniFlat p13P)
  have hL1 : L_uni.eval 1 < B := by
    simpa only [L_uni, Polynomial.eval_add, Polynomial.eval_mul, ← evalOneFlat_zero] using hl1
  have hR1 : R_uni.eval 1 < B := by
    simpa only [R_uni, Polynomial.eval_add, Polynomial.eval_mul, ← evalOneFlat_zero] using hr1
  have hLK : L_uni.eval B = R_uni.eval B := by
    change Nat.add _ _ = Nat.add _ _ at hK
    simpa only [L_uni, R_uni, Polynomial.eval_add, Polynomial.eval_mul,
      evalKron_eq B p7P hp7P.1, evalKron_eq B p7N hp7N.1,
      evalKron_eq B p11P hp11P.1, evalKron_eq B p11N hp11N.1,
      evalKron_eq B p13P hp13P.1, evalKron_eq B p13N hp13N.1,
      evalKron_eq B fP hfP.1, evalKron_eq B fN hfN.1,
      evalKron_eq B gP hgP.1, evalKron_eq B gN hgN.1,
      evalKron_eq B hP hhP.1, evalKron_eq B hN hhN.1,
      evalKron_eq B tP htP, evalKron_eq B tN htN,
      Nat.add_eq, Nat.mul_eq] using hK
  have hLR : L_uni = R_uni := poly_nat_eq_of_eval_eq hL1 hR1 hLK
  have hpsi := congrArg (psi29 A K u) hLR
  simp only [L_uni, R_uni, psi29_add, psi29_toUniFlat,
    psi29_mul_toUniFlat A K u (show 22 + 7 = 29 by rfl) _ _ hfP.2 hp7P.2,
    psi29_mul_toUniFlat A K u (show 22 + 7 = 29 by rfl) _ _ hfN.2 hp7N.2,
    psi29_mul_toUniFlat A K u (show 22 + 7 = 29 by rfl) _ _ hfP.2 hp7N.2,
    psi29_mul_toUniFlat A K u (show 22 + 7 = 29 by rfl) _ _ hfN.2 hp7P.2,
    psi29_mul_toUniFlat A K u (show 18 + 11 = 29 by rfl) _ _ hgP.2 hp11P.2,
    psi29_mul_toUniFlat A K u (show 18 + 11 = 29 by rfl) _ _ hgN.2 hp11N.2,
    psi29_mul_toUniFlat A K u (show 18 + 11 = 29 by rfl) _ _ hgP.2 hp11N.2,
    psi29_mul_toUniFlat A K u (show 18 + 11 = 29 by rfl) _ _ hgN.2 hp11P.2,
    psi29_mul_toUniFlat A K u (show 16 + 13 = 29 by rfl) _ _ hhP.2 hp13P.2,
    psi29_mul_toUniFlat A K u (show 16 + 13 = 29 by rfl) _ _ hhN.2 hp13N.2,
    psi29_mul_toUniFlat A K u (show 16 + 13 = 29 by rfl) _ _ hhP.2 hp13N.2,
    psi29_mul_toUniFlat A K u (show 16 + 13 = 29 by rfl) _ _ hhN.2 hp13P.2] at hpsi
  linear_combination hpsi

/-! ### 5. General `m`-Variable Mixed-Radix `D` Bridge (`psiRadix`) -/

lemma no_carry_digit_add {D : ℕ} (hD : 0 < D) :
    ∀ (r k₁ k₂ : ℕ),
      (∀ j ≤ r, (k₁ / D ^ j) % D + (k₂ / D ^ j) % D < D) →
      ((k₁ + k₂) / D ^ r) % D = (k₁ / D ^ r) % D + (k₂ / D ^ r) % D ∧
        (k₁ + k₂) / D ^ (r + 1) = k₁ / D ^ (r + 1) + k₂ / D ^ (r + 1)
  | 0, k₁, k₂, h => by
    have h0 : k₁ % D + k₂ % D < D := by simpa using h 0 (le_refl 0)
    have hk1 : k₁ = D * (k₁ / D) + k₁ % D := (Nat.div_add_mod k₁ D).symm
    have hk2 : k₂ = D * (k₂ / D) + k₂ % D := (Nat.div_add_mod k₂ D).symm
    have hsum : k₁ + k₂ = (k₁ % D + k₂ % D) + (k₁ / D + k₂ / D) * D := by
      conv_lhs => rw [hk1, hk2]
      ring
    simp only [pow_zero, Nat.div_one, zero_add, pow_one]
    constructor
    · rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h0]
    · rw [hsum, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt h0, zero_add]
  | r + 1, k₁, k₂, h => by
    obtain ⟨_, hdiv⟩ := no_carry_digit_add hD r k₁ k₂ (fun j hj => h j (Nat.le_succ_of_le hj))
    have hr1 : (k₁ / D ^ (r + 1)) % D + (k₂ / D ^ (r + 1)) % D < D := h (r + 1) (le_refl _)
    have h1 := (Nat.div_add_mod (k₁ / D ^ (r + 1)) D).symm
    have h2 := (Nat.div_add_mod (k₂ / D ^ (r + 1)) D).symm
    have hsum : (k₁ + k₂) / D ^ (r + 1) =
        ((k₁ / D ^ (r + 1)) % D + (k₂ / D ^ (r + 1)) % D) +
          ((k₁ / D ^ (r + 1)) / D + (k₂ / D ^ (r + 1)) / D) * D := by
      rw [hdiv]
      conv_lhs => rw [h1, h2]
      ring
    constructor
    · rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr1]
    · rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        hsum, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt hr1, zero_add]

def validRadixKeys (m D : ℕ) (degBnd : List ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (k, _) :: rest =>
    let rec chk : ℕ → List ℕ → Bool
      | _, [] => true
      | r, b :: bs => Nat.ble ((k / D ^ r) % D) b && chk (r + 1) bs
    decide (degBnd.length = m) && chk 0 degBnd && validRadixKeys m D degBnd rest

lemma validRadixKeys_digit {m D : ℕ} {degBnd : List ℕ} {k c : ℕ} {rest : List (ℕ × ℕ)}
    (h : validRadixKeys m D degBnd ((k, c) :: rest) = true) (r : Fin m) :
    (k / D ^ r.val) % D ≤ degBnd.getD r.val 0 := by
  simp only [validRadixKeys, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hlen, hchk⟩, _⟩
  have haux : ∀ (off : ℕ) (bs : List ℕ) (i : ℕ),
      i < bs.length → validRadixKeys.chk D k off bs = true →
      (k / D ^ (off + i)) % D ≤ bs.getD i 0 := by
    intro off bs
    induction bs generalizing off with
    | nil => intro i hi; simp at hi
    | cons b bs' ih =>
      intro i hi hc
      simp only [validRadixKeys.chk, Bool.and_eq_true, Nat.ble_eq] at hc
      rcases i with _ | i'
      · simpa [List.getD] using hc.1
      · have hi' : i' < bs'.length := Nat.lt_of_succ_lt_succ hi
        have hstep := ih (off + 1) i' hi' hc.2
        rw [show off + 1 + i' = off + (i' + 1) by omega] at hstep
        simpa [List.getD] using hstep
  simpa using haux 0 degBnd r.val (hlen.symm ▸ r.isLt) hchk

def evalRadixFlat {R : Type*} [CommSemiring R] (m D : ℕ) (x : Fin m → R) : List (ℕ × ℕ) → R
  | [] => 0
  | (k, c) :: rest =>
    (c : R) * (∏ r : Fin m, (x r) ^ ((k / D ^ r.val) % D)) + evalRadixFlat m D x rest

noncomputable def psiRadix {R : Type*} [CommSemiring R] (m D : ℕ) (x : Fin m → R)
    (P : Polynomial ℕ) : R :=
  P.sum fun n c => (c : R) * ∏ r : Fin m, (x r) ^ ((n / D ^ r.val) % D)

lemma psiRadix_add {R : Type*} [CommSemiring R] (m D : ℕ) (x : Fin m → R)
    (P Q : Polynomial ℕ) :
    psiRadix m D x (P + Q) = psiRadix m D x P + psiRadix m D x Q := by
  unfold psiRadix
  refine Polynomial.sum_add_index P Q _ (fun _ => by simp) (fun _ _ _ => ?_)
  push_cast
  ring

lemma psiRadix_monomial {R : Type*} [CommSemiring R] (m D : ℕ) (x : Fin m → R) (n c : ℕ) :
    psiRadix m D x (Polynomial.monomial n c) =
      (c : R) * ∏ r : Fin m, (x r) ^ ((n / D ^ r.val) % D) := by
  unfold psiRadix
  rw [Polynomial.sum_monomial_index]
  simp

lemma psiRadix_toUniFlat {R : Type*} [CommSemiring R] (m D : ℕ) (x : Fin m → R)
    (L : List (ℕ × ℕ)) :
    psiRadix m D x (toUniFlat L) = evalRadixFlat m D x L := by
  induction L with
  | nil => simp [toUniFlat, evalRadixFlat, psiRadix]
  | cons hd tl ih =>
    rcases hd with ⟨k, c⟩
    simp only [toUniFlat, evalRadixFlat, psiRadix_add, psiRadix_monomial, ih]

lemma psiRadix_mul_toUniFlat {R : Type*} [CommSemiring R] {m D : ℕ} (hD : 0 < D)
    (x : Fin m → R) {b₁ b₂ : List ℕ}
    (hb : ∀ j < m, b₁.getD j 0 + b₂.getD j 0 < D)
    (L₁ L₂ : List (ℕ × ℕ))
    (hv₁ : validRadixKeys m D b₁ L₁ = true) (hv₂ : validRadixKeys m D b₂ L₂ = true) :
    psiRadix m D x (toUniFlat L₁ * toUniFlat L₂) =
      evalRadixFlat m D x L₁ * evalRadixFlat m D x L₂ := by
  induction L₁ with
  | nil => simp [toUniFlat, evalRadixFlat, psiRadix]
  | cons hd₁ tl₁ ih₁ =>
    rcases hd₁ with ⟨k₁, c₁⟩
    have hv₁_tl : validRadixKeys m D b₁ tl₁ = true := by
      simp only [validRadixKeys, Bool.and_eq_true] at hv₁; exact hv₁.2
    simp only [toUniFlat, add_mul, psiRadix_add, ih₁ hv₁_tl, evalRadixFlat]
    congr 1
    clear ih₁
    induction L₂ with
    | nil => simp [toUniFlat, evalRadixFlat, psiRadix]
    | cons hd₂ tl₂ ih₂ =>
      rcases hd₂ with ⟨k₂, c₂⟩
      have hv₂_tl : validRadixKeys m D b₂ tl₂ = true := by
        simp only [validRadixKeys, Bool.and_eq_true] at hv₂; exact hv₂.2
      simp only [toUniFlat, mul_add, psiRadix_add, ih₂ hv₂_tl, evalRadixFlat,
        Polynomial.monomial_mul_monomial, psiRadix_monomial]
      congr 1
      have hprod : (∏ r : Fin m, (x r) ^ (((k₁ + k₂) / D ^ r.val) % D)) =
          (∏ r : Fin m, (x r) ^ ((k₁ / D ^ r.val) % D)) *
            (∏ r : Fin m, (x r) ^ ((k₂ / D ^ r.val) % D)) := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro r _
        have hnc := (no_carry_digit_add hD r.val k₁ k₂ (fun j hj => by
          have hj_lt : j < m := lt_of_le_of_lt hj r.isLt
          have d1 := validRadixKeys_digit hv₁ ⟨j, hj_lt⟩
          have d2 := validRadixKeys_digit hv₂ ⟨j, hj_lt⟩
          exact lt_of_le_of_lt (Nat.add_le_add d1 d2) (hb j hj_lt))).1
        rw [hnc, pow_add]
      rw [hprod, Nat.cast_mul]
      ring

lemma psiRadix_eq_of_mod_eq {p : ℕ} (m D : ℕ) (x : Fin m → ZMod p) {P Q : Polynomial ℕ}
    (hmod : P.map (Nat.castRingHom (ZMod p)) = Q.map (Nat.castRingHom (ZMod p))) :
    psiRadix m D x P = psiRadix m D x Q := by
  unfold psiRadix
  rw [Polynomial.sum_eq_of_subset _ (fun _ => by simp) (s := P.support ∪ Q.support) Finset.subset_union_left,
    Polynomial.sum_eq_of_subset _ (fun _ => by simp) (s := P.support ∪ Q.support) Finset.subset_union_right]
  apply Finset.sum_congr rfl
  intro n _
  have hc := congrArg (fun f : Polynomial (ZMod p) => f.coeff n) hmod
  simp only [Polynomial.coeff_map, Nat.coe_castRingHom] at hc
  rw [hc]

end MultiplicationBudget.BReflection.Kronecker
