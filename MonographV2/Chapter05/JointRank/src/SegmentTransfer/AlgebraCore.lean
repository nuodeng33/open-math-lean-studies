import BudgetAsymptotics.Main
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace MultiplicationBudget.BudgetAsymptotics.SegmentTransfer
open MultiplicationBudget.BudgetAsymptotics.Circuit
open Polynomial
noncomputable section

/-! ## Composable Multi-Step Schedule (`Reachable`) -/

/-- Multi-step reachability between registers under `Schedule` rules (`gate` and `step`),
tracking the exact multiplication count `n` and degree cap `r`. -/
inductive Reachable {R : Type*} [CommRing R] (r : ℕ) (ε : R) :
    Register R → Register R → ℕ → Prop where
  | refl (V : Register R) : Reachable r ε V V 0
  | gate {V W : Register R} {n : ℕ} {f g : R[X]}
      (hf : f ∈ V) (hg : g ∈ V) (cap : (f * g).natDegree ≤ r)
      (rest : Reachable r ε (adjoin V (f * g)) W n) :
      Reachable r ε V W (n + 1)
  | step {V W : Register R} {n : ℕ} {A D F G : R[X]}
      (ha : A ∈ V) (hd : D ∈ V) (had : A * D ∈ V)
      (hf : F ∈ V) (hg : G ∈ V)
      (cap : ((A + ε • G) * (D + ε • F)).natDegree ≤ r)
      (rest : Reachable r ε (adjoin V (corrected ε A D F G)) W n) :
      Reachable r ε V W (n + 1)

lemma Reachable.le {R : Type*} [CommRing R] {r : ℕ} {ε : R} {V W : Register R} {n : ℕ}
    (h : Reachable r ε V W n) : V ≤ W := by
  induction h with
  | refl _ => exact le_rfl
  | gate _ _ _ _ ih => exact le_sup_left.trans ih
  | step _ _ _ _ _ _ _ ih => exact le_sup_left.trans ih

lemma Reachable.trans {R : Type*} [CommRing R] {r : ℕ} {ε : R}
    {U V W : Register R} {n₁ n₂ : ℕ}
    (h₁ : Reachable r ε U V n₁) (h₂ : Reachable r ε V W n₂) :
    Reachable r ε U W (n₁ + n₂) := by
  induction h₁ with
  | refl _ => simpa using h₂
  | gate hf hg cap _ ih =>
    rw [Nat.add_right_comm]
    exact .gate hf hg cap (ih h₂)
  | step ha hd had hf hg cap _ ih =>
    rw [Nat.add_right_comm]
    exact .step ha hd had hf hg cap (ih h₂)

lemma Reachable.toSchedule {R : Type*} [CommRing R] {r : ℕ} {ε : R}
    {V W : Register R} {n : ℕ} {p : R[X]}
    (h : Reachable r ε V W n) (hp : p ∈ W) :
    Schedule r ε V n p := by
  induction h with
  | refl _ => exact .finish hp
  | gate hf hg cap _ ih => exact .gate hf hg cap (ih hp)
  | step ha hd had hf hg cap _ ih => exact .step ha hd had hf hg cap (ih hp)

lemma Reachable.single_gate {R : Type*} [CommRing R] {r : ℕ} {ε : R}
    {V : Register R} {f g : R[X]}
    (hf : f ∈ V) (hg : g ∈ V) (cap : (f * g).natDegree ≤ r) :
    Reachable r ε V (adjoin V (f * g)) 1 :=
  .gate hf hg cap (.refl _)

lemma Reachable.single_step {R : Type*} [CommRing R] {r : ℕ} {ε : R}
    {V : Register R} {A D F G : R[X]}
    (ha : A ∈ V) (hd : D ∈ V) (had : A * D ∈ V) (hf : F ∈ V) (hg : G ∈ V)
    (cap : ((A + ε • G) * (D + ε • F)).natDegree ≤ r) :
    Reachable r ε V (adjoin V (corrected ε A D F G)) 1 :=
  .step ha hd had hf hg cap (.refl _)

/-! ## Binary Powering, Monomials, and Horner in `Reachable` -/

lemma one_mem_start (R : Type*) [CommRing R] : (1 : R[X]) ∈ start R :=
  Submodule.subset_span (Set.mem_insert 1 {X})

lemma X_mem_start (R : Type*) [CommRing R] : (X : R[X]) ∈ start R :=
  Submodule.subset_span (Set.mem_insert_of_mem 1 (Set.mem_singleton X))

/-- Repeated squaring: from any `V` containing `X`, we can reach `W` containing `X^(2^j)`
for all `j ≤ K` in `K` gates, provided `2^K ≤ r`. -/
lemma reachable_pow2 {R : Type*} [CommRing R] [Nontrivial R] {r : ℕ} {ε : R}
    {V : Register R} (hX : (X : R[X]) ∈ V) (K : ℕ) (hK : 2 ^ K ≤ r) :
    ∃ W : Register R, Reachable r ε V W K ∧ ∀ j ≤ K, (X : R[X]) ^ (2 ^ j) ∈ W := by
  induction K with
  | zero =>
    refine ⟨V, .refl V, fun j hj => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    simpa using hX
  | succ k ih =>
    have hk : 2 ^ k ≤ r := (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)).trans hK
    obtain ⟨W, hreach, hmem⟩ := ih hk
    have hXk : (X : R[X]) ^ (2 ^ k) ∈ W := hmem k le_rfl
    have hmul : (X : R[X]) ^ (2 ^ k) * (X : R[X]) ^ (2 ^ k) = (X : R[X]) ^ (2 ^ (k + 1)) := by
      rw [← pow_add, pow_succ, mul_two]
    have hcap : ((X : R[X]) ^ (2 ^ k) * (X : R[X]) ^ (2 ^ k)).natDegree ≤ r := by
      rw [hmul, natDegree_X_pow]
      exact hK
    refine ⟨adjoin W ((X : R[X]) ^ (2 ^ k) * (X : R[X]) ^ (2 ^ k)),
      hreach.trans (.single_gate hXk hXk hcap), fun j hj => ?_⟩
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · rw [← hmul]; exact new_mem _ _
    · exact old_mem (hmem j (Nat.lt_succ_iff.mp hlt))

/-- Any monomial `X^e` (`e ≤ r`) can be built from `V` containing `1` and `{X^(2^j) | j < K}`
in at most `K` gates when `e < 2^K`. -/
lemma reachable_monomial_of_pow2 {R : Type*} [CommRing R] [Nontrivial R] {r : ℕ} {ε : R}
    {V : Register R} (h1 : (1 : R[X]) ∈ V)
    (K : ℕ) (hpow : ∀ j < K, (X : R[X]) ^ (2 ^ j) ∈ V)
    (e : ℕ) (he : e < 2 ^ K) (her : e ≤ r) :
    ∃ (W : Register R) (n : ℕ), n ≤ K ∧ Reachable r ε V W n ∧ (X : R[X]) ^ e ∈ W := by
  induction K generalizing V e with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0
    exact ⟨V, 0, le_rfl, .refl V, by simpa using h1⟩
  | succ k ih =>
    by_cases hlt : e < 2 ^ k
    · obtain ⟨W, n, hn, hr, hm⟩ := ih h1 (fun j hj => hpow j (Nat.lt_succ_of_lt hj)) e hlt her
      exact ⟨W, n, hn.trans (Nat.le_succ k), hr, hm⟩
    · have hsub_lt : e - 2 ^ k < 2 ^ k := by
        have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
        omega
      have hsub_r : e - 2 ^ k ≤ r := (Nat.sub_le _ _).trans her
      obtain ⟨W, n, hn, hr, hm⟩ :=
        ih h1 (fun j hj => hpow j (Nat.lt_succ_of_lt hj)) (e - 2 ^ k) hsub_lt hsub_r
      have hpk : (X : R[X]) ^ (2 ^ k) ∈ W := hr.le (hpow k (Nat.lt_succ_self k))
      have hmul : (X : R[X]) ^ (2 ^ k) * (X : R[X]) ^ (e - 2 ^ k) = (X : R[X]) ^ e := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_not_lt hlt)]
      have hcap : ((X : R[X]) ^ (2 ^ k) * (X : R[X]) ^ (e - 2 ^ k)).natDegree ≤ r := by
        rw [hmul, natDegree_X_pow]
        exact her
      refine ⟨adjoin W ((X : R[X]) ^ (2 ^ k) * (X : R[X]) ^ (e - 2 ^ k)), n + 1,
        Nat.succ_le_succ hn, hr.trans (.single_gate hpk hm hcap), ?_⟩
      rw [← hmul]
      exact new_mem _ _

/-- Horner evaluation in `X^s`: given `d` polynomials `c : ℕ → R[X]` all in `V`
and `X^s ∈ V`, with `(c j).natDegree + j * s ≤ r` for all `j < d`, we can compute
`∑ j ∈ Finset.range d, c j * (X^s)^j` in `d` gates. -/
lemma reachable_horner {R : Type*} [CommRing R] {r : ℕ} {ε : R}
    {V : Register R} {s : ℕ} (hXs : (X : R[X]) ^ s ∈ V)
    (d : ℕ) (c : ℕ → R[X]) (hc : ∀ j < d, c j ∈ V)
    (hdeg : ∀ j < d, (c j).natDegree + j * s ≤ r) :
    ∃ W : Register R, Reachable r ε V W d ∧
      (∑ j ∈ Finset.range d, c j * ((X : R[X]) ^ s) ^ j) ∈ W := by
  induction d generalizing c with
  | zero =>
    exact ⟨V, .refl V, by simp⟩
  | succ k ih =>
    have hc' : ∀ j < k, c (j + 1) ∈ V := fun j hj => hc (j + 1) (Nat.succ_lt_succ hj)
    have hdeg' : ∀ j < k, (c (j + 1)).natDegree + j * s ≤ r := fun j hj => by
      have := hdeg (j + 1) (Nat.succ_lt_succ hj)
      have : j * s ≤ (j + 1) * s := Nat.mul_le_mul_right s (Nat.le_succ j)
      omega
    obtain ⟨W, hr, hmem⟩ := ih (fun j => c (j + 1)) hc' hdeg'
    set tailSum : R[X] := ∑ j ∈ Finset.range k, c (j + 1) * ((X : R[X]) ^ s) ^ j
    have hcap : ((X : R[X]) ^ s * tailSum).natDegree ≤ r := by
      by_cases hk0 : k = 0
      · subst hk0
        simp [tailSum]
      · have hsr : s ≤ r := by
          have := hdeg 1 (by omega)
          omega
        have htail_deg : tailSum.natDegree ≤ r - s := by
          refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
          have hj' := Finset.mem_range.mp hj
          have h1 : (c (j + 1) * ((X : R[X]) ^ s) ^ j).natDegree ≤
              (c (j + 1)).natDegree + (((X : R[X]) ^ s) ^ j).natDegree := natDegree_mul_le
          have h2 : (((X : R[X]) ^ s) ^ j).natDegree ≤ j * s := by
            rw [← pow_mul]
            exact natDegree_X_pow_le (s * j) |>.trans (by rw [mul_comm])
          have h3 := hdeg (j + 1) (Nat.succ_lt_succ hj')
          have h4 : (j + 1) * s = j * s + s := by ring
          omega
        exact natDegree_mul_le.trans ((Nat.add_le_add (natDegree_X_pow_le s) htail_deg).trans
          (by omega))
    have hXsW : (X : R[X]) ^ s ∈ W := hr.le hXs
    refine ⟨adjoin W ((X : R[X]) ^ s * tailSum),
      hr.trans (.single_gate hXsW hmem hcap), ?_⟩
    have heq : ∑ j ∈ Finset.range (k + 1), c j * ((X : R[X]) ^ s) ^ j =
        c 0 + (X : R[X]) ^ s * tailSum := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, mul_one, tailSum, Finset.mul_sum]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ']
      ring
    rw [heq]
    exact Submodule.add_mem _ (old_mem (hr.le (hc 0 (Nat.zero_lt_succ k)))) (new_mem _ _)

/-! ## Base Value and First-Order Tangent (`baseVal`, `tangent`) -/

section BaseVal
variable {σ : Type*}

/-- Evaluate all parameter variables in `σ` at `0 : Point σ`, producing a polynomial in `ℝ[X]`. -/
def baseVal (P : (Param σ)[X]) : ℝ[X] :=
  P.map (MvPolynomial.eval (0 : Point σ))

lemma coeff_baseVal (P : (Param σ)[X]) (j : ℕ) :
    (baseVal P).coeff j = MvPolynomial.eval (0 : Point σ) (P.coeff j) := by
  simp [baseVal]

lemma baseVal_add (P Q : (Param σ)[X]) : baseVal (P + Q) = baseVal P + baseVal Q := by
  simp [baseVal]

lemma baseVal_mul (P Q : (Param σ)[X]) : baseVal (P * Q) = baseVal P * baseVal Q := by
  simp [baseVal]

lemma baseVal_map_C (p : ℝ[X]) : baseVal (p.map (MvPolynomial.C : ℝ →+* Param σ)) = p := by
  ext j
  simp [coeff_baseVal]

lemma baseVal_smul_X_eq_zero (e : σ) (P : (Param σ)[X]) :
    baseVal ((MvPolynomial.X e : Param σ) • P) = 0 := by
  ext j
  simp [coeff_baseVal]

/-- Exact base value of `corrected (X e) A D F G`. -/
lemma baseVal_corrected (e : σ) (A D F G : (Param σ)[X]) :
    baseVal (corrected (MvPolynomial.X e) A D F G) =
      baseVal A * baseVal F + baseVal D * baseVal G := by
  unfold corrected
  rw [baseVal_add, baseVal_add, baseVal_mul, baseVal_mul, baseVal_smul_X_eq_zero, add_zero]

end BaseVal

section Tangent
variable {σ : Type*} [Fintype σ]

/-- Linearization of a parametric polynomial `P : (Param σ)[X]` at `0` in direction `v : Point σ`. -/
def tangent (P : (Param σ)[X]) (v : Point σ) : ℝ[X] :=
  ∑ j ∈ P.support, Polynomial.C (slope (P.coeff j) v) * X ^ j

lemma slope_zero (v : Point σ) : slope (0 : Param σ) v = 0 := by
  have h0 : (0 : Param σ) = MvPolynomial.C 0 := (map_zero MvPolynomial.C).symm
  rw [h0, slope_constant]
  rfl

lemma coeff_tangent (P : (Param σ)[X]) (v : Point σ) (j : ℕ) :
    (tangent P v).coeff j = slope (P.coeff j) v := by
  unfold tangent
  rw [finsetSum_coeff]
  by_cases hj : j ∈ P.support
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hne
      simp [hne.symm]
    · intro h; exact absurd hj h
  · have h0 : P.coeff j = 0 := Polynomial.notMem_support_iff.mp hj
    rw [h0, slope_zero]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hne : b ≠ j := fun h => hj (h ▸ hb)
    simp [hne.symm]

lemma tangent_add (P Q : (Param σ)[X]) (v : Point σ) :
    tangent (P + Q) v = tangent P v + tangent Q v := by
  ext j
  simp [coeff_tangent, slope_add]

lemma tangent_map_C (p : ℝ[X]) (v : Point σ) :
    tangent (p.map (MvPolynomial.C : ℝ →+* Param σ)) v = 0 := by
  ext j
  simp [coeff_tangent, slope_constant]

lemma tangent_mul (P Q : (Param σ)[X]) (v : Point σ) :
    tangent (P * Q) v = baseVal P * tangent Q v + baseVal Q * tangent P v := by
  ext n
  rw [mul_comm (baseVal Q) (tangent P v)]
  rw [coeff_tangent, coeff_mul, coeff_add, coeff_mul, coeff_mul]
  rw [← Finset.sum_add_distrib]
  have hsum : slope (∑ x ∈ Finset.antidiagonal n, P.coeff x.1 * Q.coeff x.2) v =
      ∑ x ∈ Finset.antidiagonal n, slope (P.coeff x.1 * Q.coeff x.2) v := by
    induction Finset.antidiagonal n using Finset.cons_induction with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty, slope_zero]
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, slope_add]
      change slope (P.coeff a.1 * Q.coeff a.2) v + slope _ v = _
      rw [ih]
  rw [hsum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [slope_mul]
  change MvPolynomial.constantCoeff (P.coeff x.1) * slope (Q.coeff x.2) v +
      MvPolynomial.constantCoeff (Q.coeff x.2) * slope (P.coeff x.1) v = _
  simp only [coeff_baseVal, coeff_tangent, MvPolynomial.eval_zero]
  ring

lemma tangent_smul_X_eq_zero {e : σ} (P : (Param σ)[X]) {v : Point σ} (hv : v e = 0) :
    tangent ((MvPolynomial.X e : Param σ) • P) v = 0 := by
  ext j
  rw [coeff_tangent, show ((MvPolynomial.X e : Param σ) • P).coeff j = MvPolynomial.X e * P.coeff j from rfl, slope_mul]
  change MvPolynomial.constantCoeff (MvPolynomial.X e) * slope (P.coeff j) v +
      MvPolynomial.constantCoeff (P.coeff j) * slope (MvPolynomial.X e) v = (0 : ℝ[X]).coeff j
  rw [MvPolynomial.constantCoeff_X, zero_mul, zero_add, slope_X]
  simp [hv]

/-- Exact first-order tangent of `corrected (X e) A D F G` when `A, D` are fixed polynomials
and `v e = 0`: the `ε • (F * G)` term vanishes completely! -/
lemma tangent_corrected_fixed {e : σ} (A₀ D₀ : ℝ[X]) (F G : (Param σ)[X])
    {v : Point σ} (hv : v e = 0) :
    tangent (corrected (MvPolynomial.X e)
      (A₀.map MvPolynomial.C) (D₀.map MvPolynomial.C) F G) v =
      A₀ * tangent F v + D₀ * tangent G v := by
  unfold corrected
  rw [tangent_add, tangent_add, tangent_mul, tangent_mul,
    tangent_smul_X_eq_zero _ hv, add_zero,
    baseVal_map_C, baseVal_map_C, tangent_map_C, tangent_map_C,
    mul_zero, mul_zero, add_zero, add_zero]

/-- Characterization of `Full e (coefficients r p)` in terms of `tangent p v`. -/
lemma full_of_tangent_surj {r : ℕ} {e : σ} {p : (Param σ)[X]}
    (hsurj : ∀ q : ℝ[X], q.natDegree ≤ r → ∃ v : Point σ, v e = 0 ∧
      ∀ j : Fin (r + 1), (tangent p v).coeff j.val = q.coeff j.val) :
    Full e (coefficients r p) := by
  intro y
  let q : ℝ[X] := ∑ j : Fin (r + 1), Polynomial.C (y j) * X ^ j.val
  have hq_deg : q.natDegree ≤ r :=
    natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp j.isLt)
  obtain ⟨v, hve, hv⟩ := hsurj q hq_deg
  refine ⟨v, hve, ?_⟩
  funext j
  change slope (coefficients r p j) v = y j
  rw [coefficients, ← coeff_tangent, hv j]
  simp only [q, finsetSum_coeff]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hne
    simp [Fin.val_ne_of_ne hne.symm]
  · simp

end Tangent

/-! ## Nonzero-Point Lemmas for Polynomials over `ℝ` -/

/-- A nonzero univariate polynomial over `ℝ` with `P.eval 0 ≠ 0` has a nonzero point `η ≠ 0`
where `P.eval η ≠ 0`. -/
lemma exists_ne_zero_eval_ne_zero {P : ℝ[X]} (h0 : P.eval 0 ≠ 0) :
    ∃ η : ℝ, η ≠ 0 ∧ P.eval η ≠ 0 := by
  have hP : P ≠ 0 := fun h => h0 (by simp [h])
  have hfin : (↑(P.roots.toFinset ∪ {0}) : Set ℝ).Finite := Finset.finite_toSet _
  obtain ⟨η, hη⟩ := Set.Infinite.exists_notMem_finite Set.infinite_univ hfin
  simp only [Finset.mem_coe, Finset.mem_union, Multiset.mem_toFinset, Polynomial.mem_roots hP,
    Finset.mem_singleton, not_or] at hη
  exact ⟨η, hη.2.2, hη.2.1⟩

/-- If a matrix `M : Matrix (Fin n) (Fin n) ℝ[X]` is invertible at `η = 0`,
then there exists `η ≠ 0` where `M.map (Polynomial.eval η)` is invertible. -/
lemma exists_ne_zero_det_ne_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ[X])
    (h0 : (M.map (Polynomial.eval 0)).det ≠ 0) :
    ∃ η : ℝ, η ≠ 0 ∧ (M.map (Polynomial.eval η)).det ≠ 0 := by
  have hmap : ∀ c : ℝ, (M.map (Polynomial.eval c)).det = M.det.eval c := fun c => by
    exact (RingHom.map_det (Polynomial.evalRingHom c) M).symm
  have hdet0 : M.det.eval 0 ≠ 0 := by rwa [← hmap 0]
  obtain ⟨η, hη, hdetη⟩ := exists_ne_zero_eval_ne_zero hdet0
  exact ⟨η, hη, by rwa [hmap η]⟩

/-- Every nonzero `MvPolynomial` over an infinite domain (`ℝ`) has a point where it evaluates
to a nonzero value. -/
lemma mvPolynomial_exists_eval_ne_zero {τ : Type*} [Finite τ]
    {P : MvPolynomial τ ℝ} (hP : P ≠ 0) :
    ∃ x : τ → ℝ, MvPolynomial.eval x P ≠ 0 := by
  classical
  cases nonempty_fintype τ
  by_contra hall
  push Not at hall
  exact hP (MvPolynomial.funext_iff.mpr fun x => by simp [hall x])

end
end MultiplicationBudget.BudgetAsymptotics.SegmentTransfer
