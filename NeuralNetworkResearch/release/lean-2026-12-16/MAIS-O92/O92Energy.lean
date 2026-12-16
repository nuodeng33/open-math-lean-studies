import ConeNull
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Tactic

/-! # A single indefinite quadratic form for continuous-time saddle avoidance
Given a positive Rayleigh direction for the Jacobian A, choose a positive
non-eigenvalue c below its Rayleigh quotient. On nearby trajectory differences
z, the form Q(z)=⟪(A-cI)z,z⟫ satisfies Q' ≥ 2cQ. No time-map derivative,
isolation of equilibria, or assumed invariant manifold is required. -/

open MeasureTheory Filter Topology Metric Set Real
open scoped RealInnerProductSpace
namespace O92.Avoid
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : E → E} {x y : ℝ → E} {a b : ℝ}

def Path (F : E → E) (x : ℝ → E) : Prop :=
  ContinuousOn x (Ici 0) ∧ ∀ t : ℝ, 0 < t → HasDerivAt x (F (x t)) t

def sym (A : E →L[ℝ] E) := ∀ z w, ⟪A z,w⟫ = ⟪z,A w⟫
def energy (B : E →L[ℝ] E) (z : E) := ⟪B z,z⟫

theorem propagate (hx : Path F x) (hy : Path F y) (ha : 0 ≤ a) (hab : a ≤ b)
    (B : E →L[ℝ] E) (hs : sym B) (c : ℝ)
    (h : ∀ t ∈ Ioo a b, c * energy B (x t - y t) ≤
        ⟪B (x t - y t),F (x t)-F (y t)⟫) :
    exp (-2*c*a) * energy B (x a-y a) ≤ exp (-2*c*b) * energy B (x b-y b) := by
  let z := fun t => x t - y t
  let u := fun t => F (x t) - F (y t)
  let f := fun t => exp (-2*c*t) * energy B (z t)
  let d := fun t => exp (-2*c*t) * (-2*c) * energy B (z t) +
      exp (-2*c*t) * (⟪B (z t),u t⟫ + ⟪B (u t),z t⟫)
  have hc : ContinuousOn z (Icc a b) :=
    (hx.1.sub hy.1).mono fun _ ht => ha.trans ht.1
  have hh : ContinuousOn f (Icc a b) :=
    ContinuousOn.mul (by fun_prop) ((B.continuous.comp_continuousOn hc).inner hc)
  have hd (t : ℝ) (ht : t ∈ interior (Icc a b)) :
      HasDerivWithinAt f (d t) (interior (Icc a b)) t := by
    rw [interior_Icc] at ht
    have ht0 := ha.trans_lt ht.1
    have hz : HasDerivAt z (u t) t := (hx.2 t ht0).sub (hy.2 t ht0)
    have hB : HasDerivAt (fun s => B (z s)) (B (u t)) t :=
      B.hasFDerivAt.comp_hasDerivAt t hz
    have he : HasDerivAt (fun r : ℝ => exp (-2*c*r)) (exp (-2*c*t) * (-2*c)) t := by
      simpa using ((hasDerivAt_id' t).const_mul (-2*c)).exp
    exact (he.mul (hB.inner ℝ hz)).hasDerivWithinAt
  have hd0 (t : ℝ) (ht : t ∈ interior (Icc a b)) : 0 ≤ d t := by
    rw [interior_Icc] at ht
    dsimp only [d]
    rw [hs (u t) (z t),real_inner_comm (B (z t)) (u t)]
    have hv : c * energy B (z t) ≤ ⟪B (z t),u t⟫ := h t ht
    linarith only [mul_le_mul_of_nonneg_left hv (exp_pos (-2*c*t)).le]
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hh hd hd0
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

variable [FiniteDimensional ℝ E]
variable {A : E →L[ℝ] E} {p w : E}

theorem shift (hs : sym A) (hw : 0 < ⟪A w,w⟫) :
    ∃ (c : ℝ) (B : E →L[ℝ] E) (ε : ℝ), 0 < c ∧ 0 < ε ∧ sym B ∧ 0 < energy B w ∧
      (∀ z, B z = A z - c • z) ∧ (∀ z, ε * ‖z‖ ≤ ‖B z‖) := by
  have hn : w ≠ 0 := by intro h; simp [h] at hw
  have hp : 0 < ⟪w,w⟫ := by rw [real_inner_self_eq_norm_sq];exact sq_pos_of_pos (norm_pos_iff.mpr hn)
  obtain ⟨c,hc,hne⟩ := (Ioo_infinite (div_pos hw hp)).exists_notMem_finite
    (Module.End.finite_hasEigenvalue A.toLinearMap)
  let B := A - c • ContinuousLinearMap.id ℝ E
  have hB (z : E) : B z = A z - c • z := rfl
  have hi : Function.Injective B.toLinearMap := by
    intro y z he
    by_contra hn'
    have hb : B (y-z) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr he
    rw [hB, sub_eq_zero] at hb
    exact hne (Module.End.hasEigenvalue_of_hasEigenvector (x:=y-z)
      ⟨Module.End.mem_eigenspace_iff.mpr hb,sub_ne_zero.mpr hn'⟩)
  let e := (LinearEquiv.ofInjectiveEndo B.toLinearMap hi).toContinuousLinearEquiv
  let M := ‖(e.symm : E →L[ℝ] E)‖
  have hm : 0 < M + 1 := by unfold M; positivity
  refine ⟨c,B,1/(M+1),hc.1,one_div_pos.mpr hm,?_,?_,hB,?_⟩
  · intro z t
    rw [hB,hB,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,hs]
  · rw [energy,hB,inner_sub_left,real_inner_smul_left]
    exact sub_pos.mpr ((lt_div_iff₀ hp).mp hc.2)
  intro z
  have bound : ‖z‖ ≤ M * ‖B z‖ := by
    have h := (e.symm : E →L[ℝ] E).le_opNorm (e z)
    rw [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] at h
    exact h
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hm]
  linarith [norm_nonneg (B z)]

omit [FiniteDimensional ℝ E] in
theorem quadratic {B : E →L[ℝ] E} {c : ℝ} (hb : ∀ z, B z = A z - c • z)
    {z u : E} (hr : ‖u-A z‖ ≤ ‖B z‖) :
    c * energy B z ≤ ⟪B z,u⟫ := by
  have hl := real_inner_le_norm (B z) (-(u-A z))
  rw [norm_neg, inner_neg_right,inner_sub_right] at hl
  have he : ⟪B z, A z⟫ - c * energy B z = ‖B z‖ ^ 2 := by
    rw [energy,← real_inner_smul_right, ← inner_sub_right, ← hb,
      real_inner_self_eq_norm_sq]
  linarith only [he,hl,mul_le_mul_of_nonneg_left hr (norm_nonneg (B z))]

end
end O92.Avoid
