module

public import TensorFrontiers.TR19.Rigidity.Axis

/-! A family of partial complex structures has a common axis or a linearly moving axis. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition.BinaryMode TensorFrontiers.TR19.Pencil
open scoped RealInnerProductSpace Matrix TensorProduct Classical

namespace TensorFrontiers.TR19.Rigidity

open TensorFrontiers.TR19.Square (Family Controls weight)

variable {p : ℕ}


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J : E →ₗ[ℝ] Vec p →ₗ[ℝ] Vec p}


def FieldLaw (J : E →ₗ[ℝ] Vec p →ₗ[ℝ] Vec p) : Prop :=
  ∀ x, ‖x‖ = 1 → ∃ z, ‖z‖ = 1 ∧ PartialComplex (J x) z

def loss (J : E →ₗ[ℝ] Vec p →ₗ[ℝ] Vec p) (v : E) (z y : Vec p) : ℝ :=
  ‖v‖ ^ 2 * ⟪z,y⟫ - ⟪J v z, J v y⟫

theorem loss_diag (v : E) (z : Vec p) :
    loss J v z z = ‖v‖ ^ 2 * ‖z‖ ^ 2 - ‖J v z‖ ^ 2 := by
  rw [loss, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

theorem FieldLaw.root (h : FieldLaw J) (v : E) :
    ∃ z, ‖z‖ = ‖v‖ ∧ ∀ x y, loss J v x y = ⟪z,x⟫ * ⟪z,y⟫ := by
  by_cases hv : v = 0
  · refine ⟨0, by simp [hv], fun x y => ?_⟩
    simp [hv, loss]
  obtain ⟨z,hz,hJ⟩ := h _ (normalized hv)
  have hex : ∀ x y, ⟪J (‖v‖⁻¹ • v) x,J (‖v‖⁻¹ • v) y⟫ = ⟪x,y⟫ - ⟪z,x⟫ * ⟪z,y⟫ := by
    intro x y
    have hp := hJ.2.2 (x + y)
    rw [map_add,norm_add_sq_real,norm_add_sq_real,inner_add_right,hJ.2.2,hJ.2.2] at hp
    linarith only [hp]
  refine ⟨‖v‖ • z, by simp [norm_smul,hz], fun x y => ?_⟩
  have hj : J v = ‖v‖ • J (‖v‖⁻¹ • v) := by
    rw [← map_smul, smul_inv_smul₀ (norm_ne_zero_iff.mpr hv)]
  rw [loss, hj, LinearMap.smul_apply, LinearMap.smul_apply, real_inner_smul_left,
    real_inner_smul_right, hex, real_inner_smul_left, real_inner_smul_left]
  ring

theorem FieldLaw.det (h : FieldLaw J) (v : E) (z y : Vec p) :
    loss J v z y ^ 2 = loss J v z z * loss J v y y := by
  obtain ⟨_,_,hw⟩ := h.root v
  simp only [hw]
  ring

theorem FieldLaw.bound (h : FieldLaw J) (v : E) (y : Vec p) :
    ‖J v y‖ ^ 2 ≤ ‖y‖ ^ 2 * ‖v‖ ^ 2 := by
  obtain ⟨z,_,hw⟩ := h.root v
  have hh := hw y y
  rw [loss_diag] at hh
  nlinarith only [hh, sq_nonneg ⟪z,y⟫]

variable [FiniteDimensional ℝ E]

theorem FieldLaw.mixed (h : FieldLaw J) {f : E} (hf : ‖f‖ = 1)
    {z : Vec p} (hJ : PartialComplex (J f) z) (v : E) {y : Vec p} (hy : ⟪z,y⟫ = 0) :
    ⟪J f y, J v y⟫ = ‖y‖ ^ 2 * ⟪f,v⟫ := by
  let B : E →L[ℝ] Vec p := ((LinearMap.flip J) y).toContinuousLinearMap
  have hb : ∀ w, ‖B w‖ ^ 2 ≤ ‖y‖ ^ 2 * ‖w‖ ^ 2 := fun w => h.bound w y
  have he : ‖J f y‖ ^ 2 = ‖y‖ ^ 2 * ‖f‖ ^ 2 := by rw [hJ.2.2, hy, hf]; ring
  exact saturated_inner hb (x := f) he v

private theorem two_signs {u t b a c : ℝ}
    (h0 : b ^ 2 = u * t)
    (h1 : (b + c) ^ 2 = (u + 2 * a + 1) * t)
    (hm : (b - c) ^ 2 = (u - 2 * a + 1) * t) :
    t = c ^ 2 ∧ b = a * c ∧ (c ≠ 0 → u = a ^ 2) := by
  have ht : t = c ^ 2 := by linarith only [h0,h1,hm]
  have hb : b = a * c := by
    by_cases hc : c = 0
    · rw [hc] at ht ⊢
      rw [ht] at h0
      nlinarith only [h0]
    apply mul_right_cancel₀ hc
    rw [ht] at h1 hm
    linarith only [h1,hm]
  refine ⟨ht,hb,?_⟩
  intro hc
  rw [hb,mul_pow,ht] at h0
  exact (mul_right_cancel₀ (pow_ne_zero 2 hc) h0).symm

/-- This scalar is linear both in the slicing direction and in the test
vector. It determines every component of the defect perpendicular to z. -/
def cross (J : E →ₗ[ℝ] Vec p →ₗ[ℝ] Vec p) (f : E) (z : Vec p) (v : E) (y : Vec p) :=
  ⟪J f (J v z),y⟫

theorem FieldLaw.cross_law (h : FieldLaw J) {f : E} (hf : ‖f‖ = 1)
    {z : Vec p} (hz : ‖z‖ = 1) (hJ : PartialComplex (J f) z) (v : E)
    {y : Vec p} (hy : ⟪z,y⟫ = 0) :
    loss J v y y = cross J f z v y ^ 2 ∧
    loss J v z y = ⟪f,v⟫ * cross J f z v y ∧
    (cross J f z v y ≠ 0 → loss J v z z = ⟪f,v⟫ ^ 2) := by
  have hg := h.mixed hf hJ v hy
  have hh : ⟪J v z,J f y⟫ = -cross J f z v y := by
    rw [cross, partial_skew hJ, neg_neg]
  apply two_signs (h.det v z y)
  · have hzy : loss J (f + v) z y = loss J v z y + cross J f z v y := by
      simp only [loss, hy, map_add, LinearMap.add_apply, hJ.2.1, zero_add, inner_add_right, hh]
      ring
    have hzz : loss J (f + v) z z = loss J v z z + 2 * ⟪f,v⟫ + 1 := by
      simp only [loss_diag, map_add, LinearMap.add_apply, hJ.2.1, zero_add,
        norm_add_sq_real, hz, hf]
      ring
    have hyy : loss J (f + v) y y = loss J v y y := by
      simp only [loss_diag, map_add, LinearMap.add_apply, norm_add_sq_real, hg, hf, hJ.2.2, hy]
      ring
    rw [← hzy, ← hzz, ← hyy]
    exact h.det _ _ _
  · have hzy : loss J (v - f) z y = loss J v z y - cross J f z v y := by
      simp only [loss, hy, map_sub, LinearMap.sub_apply, hJ.2.1, sub_zero, inner_sub_right, hh]
      ring
    have hzz : loss J (v - f) z z = loss J v z z - 2 * ⟪f,v⟫ + 1 := by
      simp only [loss_diag, map_sub, LinearMap.sub_apply, hJ.2.1, sub_zero,
        norm_sub_sq_real, hz, hf, real_inner_comm f v]
      ring
    have hyy : loss J (v - f) y y = loss J v y y := by
      rw [real_inner_comm] at hg
      simp only [loss_diag, map_sub, LinearMap.sub_apply, norm_sub_sq_real, hg, hf,
        hJ.2.2, hy, real_inner_comm f v]
      ring
    rw [← hzy, ← hzz, ← hyy]
    exact h.det _ _ _

end TensorFrontiers.TR19.Rigidity
