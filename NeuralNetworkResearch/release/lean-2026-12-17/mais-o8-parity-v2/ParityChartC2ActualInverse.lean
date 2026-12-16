import ParityChartC2InverseFamily
import ParityChartC2Uniform
import ParityChartC2Base

/-! # The true paired map has the complete-box inverse used by (C.6). -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

theorem affine_margin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam c R A e : ℝ} {d y : E} (hLam : 0 < lam) (hc : lam⁻¹ ≤ c) (hR : 0 ≤ R)
    (hA : ‖d‖ ≤ A) (he : 0 ≤ e) (hy : y ∈ closedBall (0:E) R)
    (hm : c*R+A+c*e ≤ R) :
    closedBall (lam⁻¹ • (y-lam • d)) (lam⁻¹*e) ⊆ closedBall 0 R := by
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right] at hy ⊢
  rw [Metric.mem_closedBall,dist_eq_norm] at hx
  have h₁ : lam⁻¹ • (y-lam • d) = lam⁻¹ • y-d := by
    rw [smul_sub,smul_smul,inv_mul_cancel₀ hLam.ne',one_smul]
  have h₂ : ‖lam⁻¹ • (y-lam • d)‖ ≤ c*R+A := by
    rw [h₁]
    apply (norm_sub_le _ _).trans
    apply add_le_add _ hA
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hLam)]
    exact (mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hLam.le)).trans
      (mul_le_mul_of_nonneg_right hc hR)
  have h₃ := norm_add_le (x-lam⁻¹ • (y-lam • d)) (lam⁻¹ • (y-lam • d))
  rw [sub_add_cancel] at h₃
  exact h₃.trans ((add_le_add (hx.trans (mul_le_mul_of_nonneg_right hc he)) h₂).trans
    (by linarith))

theorem affine_residual_lip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {B : Set E} (hB : Convex ℝ B) {lam eps : ℝ} {b : E}
    (hf : ∀ x ∈ B, DifferentiableAt ℝ f x)
    (hD : ∀ x ∈ B, ‖fderiv ℝ f x-lam • ContinuousLinearMap.id ℝ E‖ ≤ eps)
    {x y : E} (hx : x ∈ B) (hy : y ∈ B) :
    dist (affineResidual f lam b x) (affineResidual f lam b y) ≤ eps*dist x y := by
  rw [dist_eq_norm,dist_eq_norm]
  apply hB.norm_image_sub_le_of_norm_hasFDerivWithin_le _ hD hy hx
  intro z hz
  exact (((hf z hz).hasFDerivAt.sub
     (((lam • ContinuousLinearMap.id ℝ E).hasFDerivAt).add_const b)).hasFDerivWithinAt)

def truePlane (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3)
    (m : Choice) (p : ℝ × ℝ) (x : Plane) := pairPlane η b m (p.1,p.2,x)

def dilation (s : ℝ) := ((qRay s)^2)⁻¹

def affineTranslation (b : OrthonormalBasis (Fin 3) ℝ E3)
    (m : Choice) (s : ℝ) := fixedGradient b m-qRay s • fixedGradient b Length827Bridge.full

theorem affinePair_split (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice) (s : ℝ) (x : Plane) :
    affinePair b m (s,x) = dilation s • x+dilation s • affineTranslation b m s := by
  unfold affinePair dilation affineTranslation
  rw [add_sub_assoc,smul_add]

theorem truePlane_box_inverse {η : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3} {m : Choice}
    {P : Set (ℝ × ℝ)} {R e cap γ C A : ℝ} (hR : 0 ≤ R) (he : 0 ≤ e) (hγ : 1 < γ)
    (hC : 0 ≤ C) (hmargin : cap*R+A+cap*e ≤ R)
    (hS : ∀ p ∈ P, 0 < qRay p.2 ∧ qRay p.2^2 ≤ cap ∧
      γ ≤ dilation p.2-e ∧ ‖affineTranslation b m p.2‖ ≤ A)
    (hRate : ∀ p ∈ P, ∀ x ∈ closedBall (0:Plane) R,
      rate η b m 1 (p.1,p.2,x) ≠ 0 ∧
      rate η b Length827Bridge.full (-1) (orthoStep η b m 1 (p.1,p.2,x)) ≠ 0)
    (hval : ∀ p ∈ P, ∀ x ∈ closedBall (0:Plane) R,
      dist (truePlane η b m p x) (affinePair b m (p.2,x)) ≤ e)
    (hder : ∀ p ∈ P, ∀ x ∈ closedBall (0:Plane) R,
      ‖transverseD (pairPlane η b m) (p.1,p.2,x)-affineDerivative p.2‖ ≤ e)
    (hP : ∀ p ∈ P, ∀ p' ∈ P, ∀ x ∈ closedBall (0:Plane) R,
      dist (truePlane η b m p x) (truePlane η b m p' x) ≤ C*dist p p') :
    ∃ inv : (ℝ × ℝ) → Plane → Plane,
      (∀ p ∈ P, ∀ y ∈ closedBall (0:Plane) R,
        inv p y ∈ closedBall (0:Plane) R ∧ truePlane η b m p (inv p y) = y) ∧
      (∀ p ∈ P, ∀ x ∈ closedBall (0:Plane) R,
        truePlane η b m p x ∈ closedBall (0:Plane) R → inv p (truePlane η b m p x)=x) ∧
      ∀ p ∈ P, ∀ p' ∈ P, ∀ y ∈ closedBall (0:Plane) R,
        ∀ y' ∈ closedBall (0:Plane) R,
        dist (inv p y) (inv p' y') ≤ (C/γ)*dist p p' + γ⁻¹*dist y y' := by
  let lam := fun p : ℝ × ℝ => dilation p.2
  let off := fun p : ℝ × ℝ => dilation p.2 • affineTranslation b m p.2
  have hl (p : ℝ × ℝ) (hp : p ∈ P) : 0 < lam p := inv_pos.mpr (sq_pos_of_pos (hS p hp).1)
  apply box_inverse_family (lam:=lam) (b:=off) (eps:=e) (δ:=e) (isCompact_closedBall _ _) hγ hC
  · exact fun p hp => ⟨hl p hp,(hS p hp).2.2.1⟩
  · intro p hp x hx
    have h := hval p hp x hx
    rw [dist_eq_norm,affinePair_split] at h
    exact h
  · intro p hp x hx y hy
    apply affine_residual_lip (convex_closedBall _ _) (f := truePlane η b m p) _ _ hx hy
    · intro z hz
      obtain ⟨h1,h2⟩ := hRate p hp z hz
      have h := (pairPlane_analytic h1 h2).differentiableAt
      have hj : DifferentiableAt ℝ (fun w : Plane => (p.1,p.2,w)) z := by fun_prop
      exact h.comp z hj
    · intro z hz
      have h := hder p hp z hz
      obtain ⟨h1,h2⟩ := hRate p hp z hz
      rw [transverseD_eq (pairPlane_analytic h1 h2).differentiableAt] at h
      exact h
  · intro p hp y hy
    exact affine_margin (hl p hp)
      (by change ((dilation p.2)⁻¹) ≤ cap; simpa [dilation] using (hS p hp).2.1)
      hR (hS p hp).2.2.2 he hy hmargin
  · exact hP

#print axioms truePlane_box_inverse


end MAIS.CoinLine.ParityChart
