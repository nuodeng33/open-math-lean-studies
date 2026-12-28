module

public import StructureCompetition.SharedReadout.Optimize

/-!
# Singular values of a readout on a projective circle

SHARED-READOUT.md §2. Every minimizing angle, including an arbitrary
choice in the equal-singular-value case, gives the same squared-loss
formula. One of the consequences is the exact cost of incidence.
-/

@[expose] public section
namespace StructureCompetition.SharedReadout
open Set Real
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {L S V W : Space E}

def defect (S : Space E) : Operator E := ContinuousLinearMap.id ℝ E - S.starProjection

lemma loss_defect (S : Space E) (z : E) : loss S z = ‖defect S z‖ := loss_norm S z

lemma loss_zero_iff {S : Space E} {z : E} : loss S z = 0 ↔ z ∈ S := by
  rw [loss_norm,norm_eq_zero,sub_eq_zero,eq_comm,Submodule.starProjection_eq_self_iff]

lemma loss_continuous (S : Space E) : Continuous (loss S) := by
  simp only [show loss S = fun z => ‖defect S z‖ from funext (loss_defect S)]
  exact (defect S).continuous.norm

theorem residual_le_one (W S : Space E) : ‖residual W S‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one
  intro x hx
  rw [norm_residual]
  exact (loss_le_norm S _).trans_eq hx

theorem residual_mono (h : L ≤ W) (S : Space E) :
    ‖residual L S‖ ≤ ‖residual W S‖ := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg (residual W S))
  intro x hx
  rw [norm_residual]
  exact loss_le_residual_unit S (x := (⟨x,h x.property⟩ : W)) hx

theorem prefix_residual (h : V ≤ W) (f : Frame (Vᗮ ⊓ W)) (hS : V ≤ S) :
    ‖residual W S‖ = ‖residual (Vᗮ ⊓ W) S‖ := by
  refine le_antisymm ?_ (residual_mono inf_le_right S)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg (residual _ S)) ?_
  intro z hz
  obtain ⟨v,hv,t,_,r,hr,he⟩ := decompose_target h f z.property hz
  rw [norm_residual,he,loss_add_smul (hS hv)]
  exact (mul_le_of_le_one_left (loss_nonneg _ _) hr).trans
    (loss_le_residual_unit S (x := ⟨_,direction_mem f t⟩) (direction_unit f t))

def closest (f : Frame L) (S : Space E) (t : ℝ) : Prop :=
  t ∈ Icc (0:ℝ) π ∧ ∀ s ∈ Icc (0:ℝ) π, loss S (direction f t) ≤ loss S (direction f s)

theorem closest_exists (f : Frame L) (S : Space E) : ∃ t, closest f S t := by
  obtain ⟨t,ht,h⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr pi_pos.le)
    ((loss_continuous S).comp (direction_continuous f)).continuousOn
  exact ⟨t,ht,fun _ hs => h hs⟩

lemma closest_lower {f : Frame L} {c : ℝ} (hc : closest f S c) (z : E) (hz : z ∈ L) :
    loss S (direction f c) * ‖z‖ ≤ loss S z := by
  obtain ⟨t,ht,r,hr,h⟩ := polar f hz
  rw [← hr, h,loss_smul,mul_comm]
  exact mul_le_mul_of_nonneg_left (hc.2 t ht) (abs_nonneg _)

omit [FiniteDimensional ℝ E] in
lemma tangent_orthogonal (f : Frame L) (t : ℝ) :
    ⟪direction f t,tangent f t⟫ = 0 := by
  rw [tangent_eq,direction,arc]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    f.orth,real_inner_comm f.x f.y,real_inner_self_eq_norm_sq,f.norm_x,f.norm_y]
  ring

private lemma loss_quadratic (S : Space E) (u v : E) (a b : ℝ) :
    loss S (a • u + b • v)^2 =
      a^2 * loss S u^2 + 2*a*b * ⟪defect S u,defect S v⟫ + b^2 * loss S v^2 := by
  rw [loss_defect,loss_defect,loss_defect,map_add,map_smul,map_smul,
    norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs]
  ring

theorem closest_orthogonal {f : Frame L} {c : ℝ} (hc : closest f S c) :
    ⟪defect S (direction f c),defect S (tangent f c)⟫ = 0 := by
  let u := direction f c
  let v := tangent f c
  let d := ⟪defect S u,defect S v⟫
  have h := closest_lower hc ((1:ℝ) • u + (-d) • v)
    (L.add_mem (L.smul_mem _ (direction_mem f c)) (L.smul_mem _ (tangent_mem f c)))
  have h₂ := (sq_le_sq₀ (mul_nonneg (loss_nonneg _ _) (norm_nonneg _))
    (loss_nonneg _ _)).mpr h
  have hn : ‖(1:ℝ) • u + (-d) • v‖^2 = 1+d^2 := by
    rw [one_smul,norm_add_sq_real,real_inner_smul_right,show ⟪u,v⟫ = 0 from
      tangent_orthogonal f c,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,neg_sq,
      show ‖u‖ = 1 from direction_unit f c,show ‖v‖ = 1 from tangent_unit f c]
    ring
  rw [mul_pow,hn,loss_quadratic] at h₂
  change loss S u ^ 2 * (1 + d^2) ≤
    1 ^ 2 * loss S u ^ 2 + 2 * 1 * -d * d + (-d) ^ 2 * loss S v ^ 2 at h₂
  have hv : loss S v ^ 2 ≤ 1 := by
    nlinarith [loss_nonneg S v,(loss_le_norm S v).trans_eq (tangent_unit f c)]
  change d = 0
  nlinarith [mul_le_mul_of_nonneg_left hv (sq_nonneg d),mul_nonneg
    (sq_nonneg (loss S u)) (sq_nonneg d)]

private lemma closest_split {f : Frame L} {c : ℝ} (hc : closest f S c) (t : ℝ) :
    loss S (direction f t)^2 =
      cos (t-c)^2 * loss S (direction f c)^2 + sin (t-c)^2 * loss S (tangent f c)^2 := by
  rw [rotate f c t,loss_quadratic,closest_orthogonal hc,mul_zero,add_zero]

theorem closest_tangent {f : Frame L} {c : ℝ} (hc : closest f S c) :
    loss S (tangent f c) = ‖residual L S‖ := by
  refine le_antisymm (loss_le_residual_unit S (x := ⟨_,tangent_mem f c⟩)
    (tangent_unit f c)) ?_
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (loss_nonneg _ _)
  intro z hz
  obtain ⟨t,_,r,hr,h⟩ := polar f z.property
  rw [norm_residual,h,loss_smul,hr,show ‖(z:E)‖ = 1 from hz,one_mul]
  have hmin := closest_lower hc _ (tangent_mem f c)
  rw [tangent_unit,mul_one] at hmin
  apply (sq_le_sq₀ (loss_nonneg _ _) (loss_nonneg _ _)).mp
  rw [closest_split hc]
  have hsq := (sq_le_sq₀ (loss_nonneg _ _) (loss_nonneg _ _)).mpr hmin
  nlinarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg (cos (t-c))),
    congrArg (fun x => x * loss S (tangent f c)^2) (sin_sq_add_cos_sq (t-c))]

theorem singular_formula {f : Frame L} {c : ℝ} (hc : closest f S c) (t : ℝ) :
    loss S (direction f t)^2 =
      loss S (direction f c)^2 * cos (t-c)^2 + ‖residual L S‖^2 * sin (t-c)^2 := by
  rw [closest_split hc,closest_tangent hc]
  ring

theorem singular_lower {f : Frame L} {c : ℝ} (hc : closest f S c) (t : ℝ) :
    ‖residual L S‖ * |sin (t-c)| ≤ loss S (direction f t) := by
  apply (sq_le_sq₀ (mul_nonneg (norm_nonneg (residual L S)) (abs_nonneg _)) (loss_nonneg _ _)).mp
  rw [singular_formula hc,mul_pow,sq_abs]
  exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem incidence (f : Frame L) {c : ℝ} (hc : c ∈ Icc (0:ℝ) π)
    (hz : direction f c ∈ S) : loss S (tangent f c) = ‖residual L S‖ :=
  closest_tangent (f := f) (c := c)
    ⟨hc,fun _ _ => (loss_of_mem hz).trans_le (loss_nonneg _ _)⟩

end
end StructureCompetition.SharedReadout
