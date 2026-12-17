module

public import AnalyticCoefficient
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

/-! Analytic regularity of the genuine normalized characteristic
coefficient map at the constant row scale in IE28 §2. -/
open Matrix Polynomial
open scoped BigOperators ContDiff

namespace IE28
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem smooth_prod_coeff {J : Type*} (s : Finset J) (p : J → E → ℝ[X])
    (hp : ∀ i ∈ s, ∀ k, ContDiff ℝ ω (fun y => (p i y).coeff k)) (k : ℕ) :
    ContDiff ℝ ω (fun y => ((∏ i ∈ s, p i y)).coeff k) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simpa only [Finset.prod_empty] using
      (contDiff_const : ContDiff ℝ ω (fun _ : E => (1 : ℝ[X]).coeff k))
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Polynomial.coeff_mul]
    apply ContDiff.sum
    intro a _
    exact (hp i (Finset.mem_insert_self _ _) a.1).mul
      (ih (fun j hj => hp j (Finset.mem_insert_of_mem hj)) a.2)

theorem smooth_plusCoefficient (A : E → Matrix ι ι ℝ)
    (hA : ∀ i k, ContDiff ℝ ω (fun x => A x i k)) (j : ℕ) :
    ContDiff ℝ ω (fun x => plusCoefficient (A x) j) := by
  classical
  simp only [plusCoefficient, Matrix.det_apply, Polynomial.finsetSum_coeff]
  apply ContDiff.sum
  intro σ _
  simp only [Polynomial.coeff_smul]
  simp only [Units.smul_def, zsmul_eq_mul]
  apply ContDiff.mul contDiff_const
  apply smooth_prod_coeff
  intro i _ k
  rw [show (fun x : E =>
      ((1 + (X : ℝ[X]) • polyLift (A x)) (σ i) i).coeff k) =
      fun x => (((1 : Matrix ι ι ℝ[X]) (σ i) i) +
        X * Polynomial.C (A x (σ i) i)).coeff k from rfl]
  cases k with
  | zero => simpa only [Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, add_zero] using
      (contDiff_const : ContDiff ℝ ω (fun _ : E => ((1 : Matrix ι ι ℝ[X]) (σ i) i).coeff 0))
  | succ k =>
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_mul]
    apply ContDiff.add contDiff_const
    by_cases hk : k = 0
    · simpa only [Polynomial.coeff_C, hk, if_true] using
        (hA (σ i) i)
    · simpa [Polynomial.coeff_C, hk] using (contDiff_const : ContDiff ℝ ω (fun _ : E => (0 : ℝ)))

def normalizedOldEq {n : ℕ} (c : Fin (n+1) → ℝ) (d : Fin n → ℝ) (j : Fin n) : ℝ :=
  plusCoefficient (diagonal (Fin.cons 1 d) * ordinaryL c) (j.val+1)

theorem smooth_normalizedOldEq {n : ℕ} (c : Fin (n+1) → ℝ) :
    ContDiff ℝ ω (normalizedOldEq c) := by
  apply contDiff_pi.mpr
  intro j
  unfold normalizedOldEq
  apply smooth_plusCoefficient
  intro i k
  simp only [Matrix.diagonal_mul]
  apply ContDiff.mul _ contDiff_const
  refine Fin.cases ?_ (fun l => ?_) i
  · exact contDiff_const
  · exact contDiff_apply ℝ (fun _ => ℝ) l

theorem normalizedOldEq_derivative {n : ℕ} (c : Fin (n+1) → ℝ)
    (hc : Function.Injective c) :
    ∃ e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ),
      HasFDerivAt (normalizedOldEq c) (e : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) 1 := by
  let D := fderiv ℝ (normalizedOldEq c) 1
  have H := ((smooth_normalizedOldEq c).differentiable (by simp) 1).hasFDerivAt
  have hzero (w : Fin n → ℝ) (hw : D w = 0) : w = 0 := by
    let W : Fin (n+1) → ℝ := Fin.cons (0 : ℝ) w
    have ht (j : Fin n) :
        (traceVariation (ordinaryL c) (diagonal W)).coeff (j.val+1) = 0 := by
      have hf : HasDerivAt (fun s : ℝ => (1 : Fin n → ℝ) + s • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (1 : Fin n → ℝ)
      have hs := H.comp_hasDerivAt_of_eq 0 hf (by simp)
      have hd' := ((ContinuousLinearMap.proj j) : (Fin n → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hs
      have hd : HasDerivAt (fun s : ℝ => plusCoefficient
          (diagonal (fun i => 1+s*W i) * ordinaryL c) (j.val+1)) 0 0 := by
        have hfun (s : ℝ) : Fin.cons 1 ((1 : Fin n → ℝ) + s • w) = fun i => 1+s*W i := by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp [W]
        change HasDerivAt (fun s : ℝ => normalizedOldEq c ((1 : Fin n → ℝ) + s • w) j)
          (D w j) 0 at hd'
        simpa only [normalizedOldEq, hfun, hw, Pi.zero_apply] using hd'
      have hj := ordinary_normalized_directional c W hc (q := j.val) (by have := j.isLt; omega)
      rw [ordinary_coefficient_variation c W hc (q := j.val) (by have := j.isLt; omega)]
      exact hj.unique hd
    have hw' : W = 0 := normalized_variation_injective c hc W rfl (fun j hj => by
      refine Fin.cases ?_ (fun i => ?_) j hj
      · simp
      · exact fun _ => ht i)
    funext j
    exact congrFun hw' j.succ
  have hdLin : Function.Injective D := by
    intro u v h
    exact sub_eq_zero.mp (hzero (u-v) (by rw [map_sub, h, sub_self]))
  let e := (D.toLinearMap.linearEquivOfInjective hdLin rfl).toContinuousLinearEquiv
  refine ⟨e, ?_⟩
  have he : (e : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) = D := by
    ext w j
    rfl
  simpa only [he] using H

#print axioms IE28.normalizedOldEq_derivative

end
end IE28
