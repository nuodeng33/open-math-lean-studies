module

public import StructureCompetition.SharedReadout.Spectrum

/-!
# Exact incidence and angular density

SHARED-READOUT.md §2. First impose the prefix on the available
family. Only then take the separate Grassmann closures and minimize
on the resulting exact-incidence fibers.
-/

@[expose] public section
namespace StructureCompetition.SharedReadout
open Set Real Module
open scoped RealInnerProductSpace
noncomputable section

structure SharedFamily (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] where
  V : Space E
  W : Space E
  A : Set (Space E)
  sub : V ≤ W
  frame : Frame (Vᗮ ⊓ W)
  marked : ∀ S ∈ A, V ≤ S
  through : extendsThrough V W A
  pos : 0 < width W A 1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def restrictedFamily {V W : Space E} {A : Set (Space E)}
    (h : V ≤ W) (hd : finrank ℝ V + 2 = finrank ℝ W)
    (ha : extendsThrough V W A) (hp : 0 < width W A 1) : SharedFamily E := by
  let B := {S ∈ A | V ≤ S}
  have hb : extendsThrough V W B := by
    intro z hz
    obtain ⟨S,hS,hV,hz'⟩ := ha z hz
    exact ⟨S,⟨hS,hV⟩,hV,hz'⟩
  exact ⟨V,W,B,h,complementaryFrame h hd,fun _ hS => hS.2,hb,
    hp.trans_le (width_antitone_family W 1 (family_exists hb) (fun _ hS => hS.1))⟩

variable (F : SharedFamily E) {S : Space E} {t : ℝ}

def sigma (S : Space E) : ℝ := ‖residual (F.Vᗮ ⊓ F.W) S‖

def incidentSpaces (t : ℝ) : Set (Space E) :=
  {S ∈ grass F.A | direction F.frame t ∈ S}

def density (t : ℝ) : ℝ := ⨅ S : incidentSpaces F t, sigma F S.val

lemma sigma_nonneg (S : Space E) : 0 ≤ sigma F S := norm_nonneg (residual _ S)

lemma sigma_le_one (S : Space E) : sigma F S ≤ 1 := residual_le_one _ _

lemma sigma_eq (hS : S ∈ grass F.A) : sigma F S = ‖residual F.W S‖ :=
  (prefix_residual F.sub F.frame (grass_preserves_prefix F.marked hS)).symm

lemma sigma_lower (hS : S ∈ grass F.A) : width F.W F.A 1 ≤ sigma F S := by
  rw [sigma_eq F hS,← width_grass F.W (family_exists F.through) (by decide : 0 < 1)]
  exact width_one_le_norm F.W hS

lemma incident_ne (t : ℝ) : (incidentSpaces F t).Nonempty := by
  obtain ⟨S,hS,_,hz⟩ := F.through _ (direction_mem F.frame t).2
  exact ⟨S,subset_grass _ hS,hz⟩

lemma density_le (hS : S ∈ grass F.A) (ht : direction F.frame t ∈ S) :
    density F t ≤ sigma F S :=
  ciInf_le ⟨0,by rintro _ ⟨_,rfl⟩; exact sigma_nonneg _ _⟩
    (⟨S,hS,ht⟩ : incidentSpaces F t)

theorem density_lower (t : ℝ) : width F.W F.A 1 ≤ density F t := by
  let : Nonempty (incidentSpaces F t) := (incident_ne F t).to_subtype
  exact le_ciInf fun S => sigma_lower F S.property.1

theorem density_pos (t : ℝ) : 0 < density F t := F.pos.trans_le (density_lower F t)

theorem density_le_one (t : ℝ) : density F t ≤ 1 := by
  obtain ⟨S,hS,ht⟩ := incident_ne F t
  exact (density_le F hS ht).trans (sigma_le_one F S)

theorem density_periodic (t : ℝ) : density F (t+π) = density F t := by
  have h : incidentSpaces F (t+π) = incidentSpaces F t := by
    ext S
    simp [incidentSpaces,direction_neg]
  rw [density,density,h]

def scaleOf (P : Operator E) : ℝ :=
  ‖(F.Vᗮ ⊓ F.W).subtypeL - P.comp (F.Vᗮ ⊓ F.W).subtypeL‖

lemma scaleOf_continuous : Continuous (scaleOf F) :=
  by
    have h : Continuous (fun P : Operator E =>
        (F.Vᗮ ⊓ F.W).subtypeL - P.comp (F.Vᗮ ⊓ F.W).subtypeL) :=
      continuous_const.sub (continuous_id.clm_comp continuous_const)
    exact Continuous.norm (E := ↥(F.Vᗮ ⊓ F.W : Space E) →L[ℝ] E) (α := Operator E) h

lemma scaleOf_eq (S : Space E) : scaleOf F S.starProjection = sigma F S := rfl

theorem density_attained (t : ℝ) :
    ∃ S ∈ grass F.A, direction F.frame t ∈ S ∧ sigma F S = density F t := by
  let z := direction F.frame t
  let K := projectors F.A ∩ {P : Operator E | P z = z}
  have hc : IsCompact K := (projectors_compact _).inter_right
    (isClosed_eq (continuous_id.clm_apply continuous_const) continuous_const)
  obtain ⟨S,hS,ht⟩ := incident_ne F t
  have hn : K.Nonempty := ⟨S.starProjection,hS,Submodule.starProjection_eq_self_iff.mpr ht⟩
  obtain ⟨P,⟨hP,hz⟩,hm⟩ := hc.exists_isMinOn hn (scaleOf_continuous F).continuousOn
  have hp := range_in_grass hP
  have he : direction F.frame t ∈ P.range := ⟨z,hz⟩
  refine ⟨P.range,hp,he,le_antisymm ?_ (density_le F hp he)⟩
  let : Nonempty (incidentSpaces F t) := (incident_ne F t).to_subtype
  refine le_ciInf fun T => ?_
  rw [← scaleOf_eq F P.range,← projector_range hP,← scaleOf_eq]
  exact hm (a := T.val.starProjection)
    ⟨T.property.1,Submodule.starProjection_eq_self_iff.mpr T.property.2⟩

theorem density_near (t : ℝ) {b : ℝ} (hb : b < density F t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ S ∈ grass F.A,
      loss S (direction F.frame t) ≤ ε → b < sigma F S := by
  let z := direction F.frame t
  let K := projectors F.A ∩ {P | scaleOf F P ≤ b}
  have hc : IsCompact K := (projectors_compact _).inter_right
    (isClosed_le (scaleOf_continuous F) continuous_const)
  by_cases h : K.Nonempty
  · have hcont : Continuous (fun P : Operator E => ‖z-P z‖) :=
      (continuous_const.sub (continuous_id.clm_apply continuous_const)).norm
    obtain ⟨P,⟨hP,hl⟩,hm⟩ := hc.exists_isMinOn h hcont.continuousOn
    have hp : 0 < ‖z-P z‖ := by
      apply norm_pos_iff.mpr
      intro he
      have hz : z ∈ P.range := ⟨z,(sub_eq_zero.mp he).symm⟩
      have hd := density_le F (range_in_grass hP) hz
      rw [← scaleOf_eq,← projector_range hP] at hd
      exact (not_le_of_gt hb) (hd.trans hl)
    refine ⟨_,half_pos hp,?_⟩
    intro S hS hy
    by_contra! he
    have hn : ‖z-P z‖ ≤ loss S z := by
      rw [loss_norm]
      exact hm (a := S.starProjection) ⟨hS,he⟩
    exact (not_le_of_gt (half_lt_self hp)) (hn.trans hy)
  refine ⟨1,zero_lt_one,fun S hS _ => ?_⟩
  exact lt_of_not_ge (fun he => h ⟨S.starProjection,hS,he⟩)

end
end StructureCompetition.SharedReadout
