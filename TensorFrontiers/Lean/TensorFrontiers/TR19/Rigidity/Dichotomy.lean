module

public import TensorFrontiers.TR19.Rigidity.Defect

/-! The rank-one defects of an entire pencil are fixed or linear. -/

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


theorem FieldLaw.alt (h : FieldLaw J) (v : E) (y : Vec p) : ⟪J v y,y⟫ = 0 := by
  by_cases hv : v = 0
  · simp [hv]
  obtain ⟨_,_,hj⟩ := h _ (normalized hv)
  have hh := hj.1 y
  rw [map_smul, LinearMap.smul_apply, real_inner_smul_left] at hh
  exact (mul_eq_zero.mp hh).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hv))

def pivot (J : E →ₗ[ℝ] Vec p →ₗ[ℝ] Vec p) (f : E) (z : Vec p) : E →ₗ[ℝ] Vec p where
  toFun v := J f (J v z) + ⟪f,v⟫ • z
  map_add' v w := by simp [inner_add_right, add_smul, add_add_add_comm]
  map_smul' c v := by simp [real_inner_smul_right, smul_add, mul_smul]

theorem cross_perp {f : E} {z : Vec p} (hJ : PartialComplex (J f) z) (v : E) :
    ⟪z,J f (J v z)⟫ = 0 := by
  rw [real_inner_comm, partial_skew hJ, hJ.2.1, inner_zero_right, neg_zero]

variable [FiniteDimensional ℝ E]

private theorem split_pivot (h : FieldLaw J) {f : E} (hf : ‖f‖ = 1)
    {z : Vec p} (hz : ‖z‖ = 1) (hJ : PartialComplex (J f) z) :
    (∀ v, J v z = 0) ∨ ∀ v, loss J v z z = ⟪f,v⟫ ^ 2 := by
  by_cases hh : ∀ v y, ⟪z,y⟫ = 0 → cross J f z v y = 0
  · left
    intro v
    have hc := hh v _ (cross_perp hJ v)
    rw [cross,real_inner_self_eq_norm_sq,hJ.2.2,real_inner_comm,h.alt] at hc
    exact norm_eq_zero.mp (by nlinarith only [hc])
  push Not at hh
  obtain ⟨u,y,hy,hu⟩ := hh
  let X : E → ℝ := fun v => cross J f z v y
  have hX (v : E) (hv : X v ≠ 0) := (h.cross_law hf hz hJ v hy).2.2 hv
  right
  intro v
  by_cases hv : X v = 0
  · have hp : X (u + v) = X u + X v := by simp [X, cross, inner_add_left]
    have hm : X (u - v) = X u - X v := by simp [X, cross, inner_sub_left]
    have p1 := hX (u + v) (by rwa [hp, hv, add_zero])
    have m1 := hX (u - v) (by rwa [hm, hv, sub_zero])
    have e1 := hX u hu
    simp only [loss_diag, hz, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      norm_add_sq_real, norm_sub_sq_real, inner_add_right, inner_sub_right] at p1 m1 e1 ⊢
    linarith only [p1,m1,e1]
  exact hX v hv

private theorem expand_loss (h : FieldLaw J) {f : E} (hf : ‖f‖ = 1)
    {z : Vec p} (hz : ‖z‖ = 1) (hJ : PartialComplex (J f) z) (v : E) (y : Vec p) :
    loss J v y y = cross J f z v y ^ 2 +
      2 * ⟪z,y⟫ * ⟪f,v⟫ * cross J f z v y + ⟪z,y⟫ ^ 2 * loss J v z z := by
  have ht : ⟪z,y - ⟪z,y⟫ • z⟫ = 0 := by
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hz]
    ring
  obtain ⟨h1,h2,_⟩ := h.cross_law hf hz hJ v ht
  have hc : cross J f z v (y - ⟪z,y⟫ • z) = cross J f z v y := by
    rw [cross,inner_sub_right,real_inner_smul_right,real_inner_comm z, cross_perp hJ]
    simp [cross]
  obtain ⟨w, _, hw⟩ := h.root v
  rw [hw, hc, inner_sub_right, real_inner_smul_right] at h1 h2
  rw [hw, hw]
  linarith only [h1,congrArg (fun r : ℝ => 2 * ⟪z,y⟫ * r) h2]

/-- A rank-one quadratic defect has just two kinds of variation.
The second alternative gives a *linear isometry*, including its signs. -/
theorem FieldLaw.classify (h : FieldLaw J) {f : E} (hf : ‖f‖ = 1) :
    (∃ z : Vec p, ‖z‖ = 1 ∧ ∀ v y, loss J v y y = ‖v‖ ^ 2 * ⟪z,y⟫ ^ 2) ∨
    ∃ L : E →ₗᵢ[ℝ] Vec p, ∀ v y, loss J v y y = ⟪L v,y⟫ ^ 2 := by
  obtain ⟨z,hz,hJ⟩ := h f hf
  rcases split_pivot h hf hz hJ with hfix|hmov
  · left
    refine ⟨z,hz,fun v y => ?_⟩
    rw [expand_loss h hf hz hJ, cross, loss_diag, hfix, hz]
    simp [mul_comm]
  right
  have hn (v : E) : ‖pivot J f z v‖ = ‖v‖ := by
    have hh := hmov v
    rw [loss_diag, hz] at hh
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖J f (J v z) + ⟪f,v⟫ • z‖ ^ 2 = _
    have hp := cross_perp hJ v
    rw [real_inner_comm] at hp
    rw [norm_add_sq_real, hJ.2.2, real_inner_smul_right, hp, norm_smul, hz,
      Real.norm_eq_abs, mul_one, sq_abs, real_inner_comm, h.alt]
    linarith only [hh]
  refine ⟨⟨pivot J f z,hn⟩,fun v y => ?_⟩
  change _ = ⟪J f (J v z) + ⟪f,v⟫ • z,y⟫ ^ 2
  rw [expand_loss h hf hz hJ, hmov v, cross, inner_add_left, real_inner_smul_left]
  ring

end TensorFrontiers.TR19.Rigidity
