module

public import StructureCompetition.SharedReadout.Lower
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Tactic.Module

/-!
# A projective parametrization of the orthogonal complement

SHARED-READOUT.md §§1–2. Work in the ambient space throughout, so the
readout spaces may extend outside the target subspace.
-/

@[expose] public section

namespace StructureCompetition.SharedReadout
open Real Set Module
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Frame (L : Space E) where
  x : E
  y : E
  mem_x : x ∈ L
  mem_y : y ∈ L
  norm_x : ‖x‖ = 1
  norm_y : ‖y‖ = 1
  orth : ⟪x,y⟫ = 0
  expand : ∀ z ∈ L, ⟪x,z⟫ • x + ⟪y,z⟫ • y = z

variable {L V W : Space E}

def frameOfRank [FiniteDimensional ℝ E] (L : Space E) (h : finrank ℝ L = 2) :
    Frame L := by
  let b := (stdOrthonormalBasis ℝ L).reindex (finCongr h)
  refine ⟨b 0,b 1,(b 0).property,(b 1).property,b.orthonormal.norm_eq_one 0,
    b.orthonormal.norm_eq_one 1,b.orthonormal.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1),?_⟩
  intro z hz
  have hb := b.sum_repr' (⟨z,hz⟩ : L)
  rw [Fin.sum_univ_two] at hb
  exact congrArg Subtype.val hb

def complementaryFrame [FiniteDimensional ℝ E] (h : V ≤ W)
    (hd : finrank ℝ V + 2 = finrank ℝ W) : Frame (Vᗮ ⊓ W) :=
  frameOfRank _ (Submodule.finrank_add_inf_finrank_orthogonal' h hd)

def direction (f : Frame L) (t : ℝ) : E := arc f.x f.y t

def tangent (f : Frame L) (t : ℝ) : E := direction f (t + π/2)

lemma direction_mem (f : Frame L) (t : ℝ) : direction f t ∈ L :=
  L.add_mem (L.smul_mem _ f.mem_x) (L.smul_mem _ f.mem_y)

lemma direction_unit (f : Frame L) (t : ℝ) : ‖direction f t‖ = 1 :=
  norm_arc f.norm_x f.norm_y f.orth t

lemma tangent_mem (f : Frame L) (t : ℝ) : tangent f t ∈ L :=
  direction_mem _ _

lemma tangent_unit (f : Frame L) (t : ℝ) : ‖tangent f t‖ = 1 :=
  direction_unit _ _

lemma tangent_eq (f : Frame L) (t : ℝ) :
    tangent f t = (-sin t) • f.x + cos t • f.y := by
  rw [tangent,direction,arc,cos_add_pi_div_two,sin_add_pi_div_two]

lemma direction_neg (f : Frame L) (t : ℝ) : direction f (t + π) = -direction f t := by
  simp only [direction,arc,cos_add_pi,sin_add_pi,neg_smul]
  abel

lemma rotate (f : Frame L) (s t : ℝ) :
    direction f t = cos (t-s) • direction f s + sin (t-s) • tangent f s := by
  rw [tangent_eq,direction,direction,arc,arc]
  conv_lhs =>
    rw [show t = s+(t-s) by ring,cos_add,sin_add]
  module

lemma direction_continuous (f : Frame L) : Continuous (direction f) :=
  (continuous_cos.smul continuous_const).add (continuous_sin.smul continuous_const)

private theorem half_circle (f : Frame L) {z : E} (hz : z ∈ L) (hn : ‖z‖ = 1)
    (hy : 0 ≤ ⟪f.y,z⟫) :
    ∃ t ∈ Icc (0:ℝ) π, direction f t = z := by
  have hx := abs_real_inner_le_norm f.x z
  rw [f.norm_x,hn,mul_one,abs_le] at hx
  have he := congrArg (fun p => ⟪p,z⟫) (f.expand z hz)
  simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hn,one_pow] at he
  let a := ⟪f.x,z⟫
  refine ⟨arccos a,⟨arccos_nonneg _,arccos_le_pi _⟩,?_⟩
  have hd : 1 - a^2 = ⟪f.y,z⟫^2 := by unfold a; nlinarith
  rw [direction,arc,sin_arccos,hd,sqrt_sq_eq_abs,abs_of_nonneg hy,cos_arccos hx.1 hx.2]
  exact f.expand z hz

theorem projective_direction (f : Frame L) {z : E} (hz : z ∈ L) (hn : ‖z‖ = 1) :
    ∃ t ∈ Icc (0:ℝ) π, direction f t = z ∨ direction f t = -z := by
  rcases le_total 0 ⟪f.y,z⟫ with hy | hy
  · obtain ⟨t,ht,he⟩ := half_circle f hz hn hy
    exact ⟨t,ht,Or.inl he⟩
  · obtain ⟨t,ht,he⟩ := half_circle f (L.neg_mem hz) ((norm_neg _).trans hn)
      (by rw [inner_neg_right]; exact neg_nonneg.mpr hy)
    exact ⟨t,ht,Or.inr he⟩

theorem polar (f : Frame L) {z : E} (hz : z ∈ L) :
    ∃ t ∈ Icc (0:ℝ) π, ∃ r : ℝ, |r| = ‖z‖ ∧ z = r • direction f t := by
  by_cases h : z = 0
  · exact ⟨0,⟨le_rfl,pi_pos.le⟩,0,by simp [h],by simp [h]⟩
  have hn : ‖(‖z‖:ℝ)⁻¹ • z‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) h
  obtain ⟨t,ht,hz'⟩ := projective_direction f (L.smul_mem _ hz) hn
  refine ⟨t,ht,?_⟩
  rcases hz' with he | he
  · exact ⟨‖z‖,abs_of_nonneg (norm_nonneg _),by
      rw [he,smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]⟩
  · exact ⟨-‖z‖,by rw [abs_neg,abs_of_nonneg (norm_nonneg _)],by
      rw [he,neg_smul,smul_neg,neg_neg,smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]⟩

/-- Every unit target is a vector of V plus a signed radial multiple
of a projective direction in its two-dimensional complement. -/
theorem decompose_target [FiniteDimensional ℝ E] (h : V ≤ W) (f : Frame (Vᗮ ⊓ W))
    {z : E} (hz : z ∈ W) (hn : ‖z‖ = 1) :
    ∃ v ∈ V, ∃ t ∈ Icc (0:ℝ) π, ∃ r : ℝ, |r| ≤ 1 ∧ z = v + r • direction f t := by
  have hp : V.starProjection z ∈ V := (V.orthogonalProjectionOnto z).property
  have hl : z - V.starProjection z ∈ Vᗮ ⊓ W :=
    ⟨Submodule.sub_starProjection_mem_orthogonal z,W.sub_mem hz (h hp)⟩
  obtain ⟨t,ht,r,hr,he⟩ := polar f hl
  refine ⟨_,hp,t,ht,r,?_,?_⟩
  · rw [hr,← dist_eq_norm,V.dist_starProjection_eq_infDist]
    exact (loss_le_norm V z).trans_eq hn
  · rw [←he,add_sub_cancel]

end
end StructureCompetition.SharedReadout
