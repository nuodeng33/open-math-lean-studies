module

public import SignBudget.Model
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal

@[expose] public section

/-!
# A Chebyshev lower bound for all multiplication budgets

The odd part is used solely for the degree estimate. It is never counted
as a program with the same budget.
-/

set_option autoImplicit false

open Set Polynomial
open scoped Polynomial
noncomputable section
namespace SignBudget

variable {p : Poly} {δ ε : ℝ} {r m : ℕ}

/-- The odd part has the form `x Q(x²)`, with degree control on `Q`. -/
theorem odd_part_repr (hp : p.natDegree ≤ 2*r+2) :
    ∃ Q : Poly, Q.natDegree ≤ r ∧
    ∀ x : ℝ, (p.eval x - p.eval (-x))/2 = x * Q.eval (x^2) := by
  let f : ℕ → Poly := fun i => if Odd i then C (p.coeff i) * X^(i/2) else 0
  refine ⟨∑ i ∈ p.support, f i, natDegree_sum_le_of_forall_le _ _ ?_, ?_⟩
  · intro i hi
    have hi' := (le_natDegree_of_mem_supp i hi).trans hp
    dsimp [f]
    split_ifs with h
    · apply (natDegree_C_mul_le _ _).trans
      rw [natDegree_X_pow]
      obtain ⟨k, hk⟩ := h
      omega
    · simp
  · intro x
    rw [eval_eq_sum (p := p) (x := x), eval_eq_sum (p := p) (x := -x),
        sum_def, sum_def, ← Finset.sum_sub_distrib, Finset.sum_div, eval_finsetSum,
        Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rcases Nat.even_or_odd i with h | h
    · simp [f, (show ¬Odd i by rintro ⟨j,hj⟩; obtain ⟨k,hk⟩ := h; omega), h.neg_pow]
    · have hh : 2*(i/2)+1=i := by
        obtain ⟨k,hk⟩ := h
        omega
      simp only [h.neg_pow, f, h, ite_true, eval_mul, eval_C, eval_pow, eval_X, ← pow_mul]
      have hpow : x^(2*(i/2))*x=x^i := by rw [← pow_succ, hh]
      rw [← hpow]
      ring

private theorem eval_T_gap (hδ : 0 < δ) (h1 : δ < 1) (N : ℕ) :
    (Chebyshev.T ℝ N).eval ((1+δ^2)/(1-δ^2)) =
      (((1-δ)/(1+δ))^N + (((1-δ)/(1+δ))^N)⁻¹)/2 := by
  have hq : 0 < (1-δ)/(1+δ) := div_pos (by linarith) (by linarith)
  have ht : (1+δ^2)/(1-δ^2) = Real.cosh (Real.log ((1-δ)/(1+δ))) := by
    rw [Real.cosh_log hq]
    have hA : 0 < 1 - δ^2 := by nlinarith
    have hB : 0 < 1 - δ := by linarith
    field_simp
    ring
  rw [ht, Chebyshev.T_real_cosh, Int.cast_natCast, Real.cosh_eq, Real.exp_neg,
    Real.exp_natCast_mul, Real.exp_log hq]

private theorem squared_bound {Q : Poly} (he : Fits p δ ε)
    (hQ : ∀ x : ℝ, (p.eval x - p.eval (-x))/2 = x * Q.eval (x^2))
    {b : ℝ} (hb : ε ≤ b) (hb' : b ≤ 1)
    (x : ℝ) (hx : x ∈ Icc δ 1) :
    |1+b^2 - x^2 * Q.eval (x^2)^2| ≤ 2*b := by
  obtain ⟨hpos,hneg⟩ := he.2 x hx
  rw [abs_le] at hpos hneg
  have hlow : 1-b ≤ x * Q.eval (x^2) := by linarith [hQ x]
  have hhigh : x * Q.eval (x^2) ≤ 1+b := by linarith [hQ x]
  rw [← mul_pow, abs_le]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hhigh) (show 0 ≤ 1+b+x*Q.eval (x^2) by linarith)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hlow) (show 0 ≤ x*Q.eval (x^2)+(1-b) by linarith)]


/-- An unrestricted polynomial degree bound on the same two real intervals. -/
theorem lower_of_natDegree (hδ : 0 < δ) (h1 : δ < 1)
    (hp : p.natDegree ≤ 2*r+2) (he : Fits p δ ε) :
    ((1-δ)/(1+δ))^(2*r+1) ≤ ε := by
  obtain ⟨Q,hdeg,hQ⟩ := odd_part_repr hp
  let N := 2*r+1
  let q := (1-δ)/(1+δ)
  have hq : 0 < q := div_pos (by linarith) (by linarith)
  have hq1 : q ≤ 1 := (div_le_one (by linarith : 0 < 1+δ)).mpr (by linarith)
  have hqN : 0 < q^N := pow_pos hq N
  have hqN1 : q^N ≤ 1 := pow_le_one₀ hq.le hq1
  change q^N ≤ ε
  by_contra! hbad
  let b := (ε+q^N)/2
  have hb : ε ≤ b := by dsimp [b]; linarith
  have hb' : b < q^N := by dsimp [b]; linarith
  have hb1 : b ≤ 1 := hb'.le.trans hqN1
  have hbp : 0 < b := by dsimp [b]; linarith [he.1]
  let L : Poly := C ((1+δ^2)/2) - C ((1-δ^2)/2)*X
  let S : Poly := C (1+b^2) - X*Q^2
  let H := C ((2*b)⁻¹) * S.comp L
  have hL : L.natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp)
      ((natDegree_C_mul_le _ _).trans (by simp)))
  have hS : S.natDegree ≤ N := by
    apply (natDegree_sub_le _ _).trans
    refine max_le (by simp) (natDegree_mul_le.trans ?_)
    rw [natDegree_X, natDegree_pow]
    dsimp [N]
    omega
  have hH : H.degree ≤ N := by
    apply degree_le_of_natDegree_le
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_comp]
    exact (Nat.mul_le_mul hS hL).trans (by simp)
  have hδ2 : 0 < 1-δ^2 := by nlinarith
  have hbnd : ∀ y ∈ Icc (-1) 1, |H.eval y| ≤ 1 := by
    intro y hy
    have hY : L.eval y = (1+δ^2)/2 - ((1-δ^2)/2)*y := by simp [L]
    have hlo : δ^2 ≤ L.eval y := by
      rw [hY]
      nlinarith [mul_nonneg hδ2.le (sub_nonneg.mpr hy.2)]
    have hhi : L.eval y ≤ 1 := by
      rw [hY]
      nlinarith [mul_nonneg hδ2.le (sub_nonneg.mpr hy.1)]
    let x := Real.sqrt (L.eval y)
    have hsq : x^2 = L.eval y := Real.sq_sqrt (by linarith [sq_nonneg δ])
    have hx0 : 0 ≤ x := Real.sqrt_nonneg _
    have hx : x ∈ Icc δ 1 := ⟨by nlinarith, by nlinarith⟩
    have h := squared_bound he hQ hb hb1 x hx
    rw [hsq] at h
    simp only [H, S, eval_mul, eval_C, eval_comp, eval_sub, eval_X, eval_pow,
      abs_mul, abs_inv, abs_of_pos (show 0 < 2*b by positivity)]
    exact (inv_mul_le_iff₀ (by positivity : 0 < 2*b)).mpr (by simpa using h)
  have hx : 1 ≤ (1+δ^2)/(1-δ^2) :=
    (one_le_div hδ2).mpr (by nlinarith [sq_nonneg δ])
  have h := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
    (k := 0) hx hH hbnd
  have hl : L.eval ((1+δ^2)/(1-δ^2)) = 0 := by
    simp only [L, eval_sub, eval_C, eval_mul, eval_X]
    field_simp
    ring
  simp only [Function.iterate_zero_apply, H, S, eval_mul, eval_C, eval_comp, hl,
    eval_sub, eval_X, eval_pow, zero_mul, sub_zero, eval_T_gap hδ h1 N] at h
  change (2*b)⁻¹ * (1+b^2) ≤ (q^N + (q^N)⁻¹)/2 at h
  have hfinal : 0 < (q^N-b)*(1-b*q^N) := by
    have hbb : b*q^N < 1 := (mul_le_of_le_one_right hbp.le hqN1).trans_lt
      (hb'.trans_le hqN1)
    exact mul_pos (by linarith) (by linarith)
  field_simp at h
  nlinarith

/-- Chebyshev lower bound including budgets zero and one. -/
theorem degree_lower (m : ℕ) (hδ : 0 < δ) (h1 : δ < 1) :
    ((1-δ)/(1+δ))^(2*((2^m-1)/2)+1) ≤ E m δ := by
  apply le_E
  intro p hp ε he
  exact lower_of_natDegree hδ h1 (hp.bound.trans (by omega)) he

/-- For every positive budget, use the degree bound 2^m - 1 on the odd part. -/
theorem degree_lower_pos (hm : 0 < m) (hδ : 0 < δ) (h1 : δ < 1) :
    ((1-δ)/(1+δ))^(2^m-1 : ℕ) ≤ E m δ := by
  cases m with
  | zero => omega
  | succ k =>
    have h := degree_lower (k+1) hδ h1
    convert h using 2
    rw [pow_succ]
    have hp : 0 < (2:ℕ)^k := by positivity
    omega

end SignBudget
