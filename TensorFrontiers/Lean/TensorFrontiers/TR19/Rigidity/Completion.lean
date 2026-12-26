module

public import TensorFrontiers.TR19.Rigidity.Profile
public import TensorFrontiers.TR19.Clifford.Polar

/-! Restrict a fixed kernel or adjoin one missing coordinate. Both give Clifford systems. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition.BinaryMode TensorFrontiers.TR19.Pencil
open scoped RealInnerProductSpace Matrix TensorProduct Classical

namespace TensorFrontiers.TR19.Rigidity

open TensorFrontiers.TR19.Square (Family Controls weight)

variable {k p : ℕ}


open Clifford Module

theorem transverse_dim {e : Vec k} (he : ‖e‖ = 1) : finrank ℝ (Transverse e) = k - 1 := by
  let A := innerₗ (Vec k) e
  have hr : LinearMap.range A = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro t
    exact ⟨t • e, show ⟪e,t • e⟫ = t by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq,he,one_pow,mul_one]⟩
  have hh := A.finrank_range_add_finrank_ker
  rw [hr, finrank_vec] at hh
  have hh' : 1 + finrank ℝ (Transverse e) = k := by simpa [A,Transverse] using hh
  omega

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J : E →ₗ[ℝ] Vec p →ₗ[ℝ] Vec p}

theorem FieldLaw.skew (h : FieldLaw J) (v : E) (y z : Vec p) :
    ⟪J v y,z⟫ = -⟪y,J v z⟫ := by
  have a := h.alt v (y+z)
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,h.alt,h.alt,
    real_inner_comm y (J v z)] at a
  linarith only [a]

def restrictField {z : Vec p} (hker : ∀ v, J v z = 0) (h : FieldLaw J) :
    E →ₗ[ℝ] Op (Transverse z) where
  toFun v := (J v).restrict (fun y _ => show ⟪z,J v y⟫ = 0 by
    have he := h.skew v z y
    rwa [hker v,inner_zero_left,eq_comm,neg_eq_zero] at he)
  map_add' v w := by
    ext y : 1
    exact Subtype.ext (by change J (v + w) y.val = _; rw [map_add]; rfl)
  map_smul' a v := by
    ext y : 1
    exact Subtype.ext (by change J (a • v) y.val = _; rw [map_smul]; rfl)

theorem fixed_dvd [FiniteDimensional ℝ E] (h : FieldLaw J) {z : Vec p} (hz : ‖z‖ = 1)
    (hg : ∀ v y, loss J v y y = ‖v‖ ^ 2 * ⟪z,y⟫ ^ 2) :
    hrDim (finrank ℝ E) ∣ p - 1 := by
  have hker (v) : J v z = 0 := by
    have he := hg v z
    rw [loss_diag,real_inner_self_eq_norm_sq,hz] at he
    exact norm_eq_zero.mp (by nlinarith only [he])
  have hs : SkewNorm (restrictField hker h) := by
    refine ⟨fun v y => h.alt v y.val, fun v y => ?_⟩
    have he := hg v y.val
    rw [loss_diag,show ⟪z,y.val⟫ = 0 from y.property] at he
    change ‖J v y.val‖ ^ 2 = ‖v‖ ^ 2 * ‖y.val‖ ^ 2
    linarith only [he]
  rw [← transverse_dim hz]
  exact hs.dvd

def completeField (J : E →ₗ[ℝ] Vec p →ₗ[ℝ] Vec p) (L : E →ₗᵢ[ℝ] Vec p) :
    E →ₗ[ℝ] Op (Pair (Vec p) ℝ) where
  toFun v :=
    { toFun := fun y => WithLp.toLp 2 (J v y.ofLp.1 + y.ofLp.2 • L v, -⟪L v,y.ofLp.1⟫)
      map_add' := by
        intro y w
        apply (WithLp.linearEquiv 2 ℝ (Vec p × ℝ)).injective
        simp [inner_add_right, add_smul, add_add_add_comm]
        exact add_comm _ _
      map_smul' := by
        intro c y
        apply (WithLp.linearEquiv 2 ℝ (Vec p × ℝ)).injective
        simp [real_inner_smul_right, mul_smul, smul_add] }
  map_add' v w := by
    ext y : 1
    apply (WithLp.linearEquiv 2 ℝ (Vec p × ℝ)).injective
    simp [inner_add_left, smul_add, add_add_add_comm]
    exact add_comm _ _
  map_smul' c v := by
    ext y : 1
    apply (WithLp.linearEquiv 2 ℝ (Vec p × ℝ)).injective
    simp [real_inner_smul_left, smul_add, smul_comm c]

theorem moving_dvd [FiniteDimensional ℝ E] (h : FieldLaw J)
    {L : E →ₗᵢ[ℝ] Vec p} (hg : ∀ v y, loss J v y y = ⟪L v,y⟫ ^ 2) :
    hrDim (finrank ℝ E) ∣ p + 1 := by
  have hker (v) : J v (L v) = 0 := by
    have he := hg v (L v)
    rw [loss_diag,real_inner_self_eq_norm_sq,L.norm_map] at he
    exact norm_eq_zero.mp (by nlinarith only [he])
  have hs : SkewNorm (completeField J L) := by
    constructor
    · intro v w
      rw [WithLp.prod_inner_apply]
      change ⟪J v w.ofLp.1 + w.ofLp.2 • L v,w.ofLp.1⟫ + ⟪-⟪L v,w.ofLp.1⟫, w.ofLp.2⟫ = 0
      rw [inner_add_left,h.alt,real_inner_smul_left]
      change 0 + w.ofLp.2 * ⟪L v,w.ofLp.1⟫ + (w.ofLp.2 * -⟪L v,w.ofLp.1⟫) = 0
      ring
    intro v w
    have hz : ⟪J v w.ofLp.1,L v⟫ = 0 := by
      rw [h.skew,hker,inner_zero_right,neg_zero]
    have he := hg v w.ofLp.1
    rw [loss_diag] at he
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2 w]
    change ‖J v w.ofLp.1 + w.ofLp.2 • L v‖ ^ 2 + ‖-⟪L v,w.ofLp.1⟫‖ ^ 2 =
      ‖v‖ ^ 2 * (‖w.ofLp.1‖ ^ 2 + ‖w.ofLp.2‖ ^ 2)
    rw [norm_add_sq_real,real_inner_smul_right,hz,norm_smul,L.norm_map,norm_neg,
      mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
    linarith only [he]
  have hd := hs.dvd
  rwa [dim_pair,finrank_vec,finrank_self] at hd

theorem sharp_requires_neighbor (hk : 2 ≤ k) (hp : Odd p) {A : Family k p}
    (h : Controls A 1) (hw : weight A = k * (p - 1 : ℝ) + 1) :
    HRAdmissible k (p - 1) ∨ HRAdmissible k (p + 1) := by
  obtain ⟨e,U,hU⟩ := common_axis hk hp h hw
  obtain ⟨f,hf⟩ := hU.unit_normal hk
  unfold HRAdmissible
  rw [← transverse_dim hU.unit]
  rcases hU.law.classify hf with ⟨z,hz,hg⟩|⟨L,hg⟩
  · exact Or.inl (fixed_dvd hU.law hz hg)
  exact Or.inr (moving_dvd hU.law hg)

end TensorFrontiers.TR19.Rigidity
