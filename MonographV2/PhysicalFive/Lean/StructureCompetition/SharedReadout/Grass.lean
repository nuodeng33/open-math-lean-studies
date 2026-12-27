module

public import StructureCompetition.SharedReadout.Upper
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Compact closure of the admissible readout spaces

We work in operator norm on orthogonal projectors. Distance less
than one already forces equal dimension, so this construction is
precisely closure separately in each dimension. A prescribed prefix
is retained when closure is taken after restricting the family.
See SHARED-READOUT.md lines 19–22 and 51–60.
-/

@[expose] public section
namespace StructureCompetition.SharedReadout
open Set Module
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Operator (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := E →L[ℝ] E

variable [FiniteDimensional ℝ E] {S T V W : Space E} {A : Set (Space E)}

def projectors (A : Set (Space E)) : Set (Operator E) :=
  closure ((fun S : Space E => S.starProjection) '' A)

def grass (A : Set (Space E)) : Set (Space E) := {S | S.starProjection ∈ projectors A}

lemma subset_grass (A : Set (Space E)) : A ⊆ grass A :=
  fun S hS => subset_closure ⟨S,hS,rfl⟩

lemma projection_norm_le (S : Space E) : ‖S.starProjection‖ ≤ 1 :=
  S.starProjection.opNorm_le_bound zero_le_one fun z => by
    simpa only [one_mul] using S.norm_starProjection_apply_le z

theorem projectors_compact (A : Set (Space E)) : IsCompact (projectors A) := by
  refine (isCompact_closedBall (0 : Operator E) 1).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ Metric.isClosed_closedBall)
  rintro _ ⟨S,_,rfl⟩
  simpa only [Metric.mem_closedBall,dist_zero_right] using projection_norm_le S

theorem projector_range {P : Operator E} (hP : P ∈ projectors A) :
    P = P.range.starProjection := by
  have hc : IsClosed {Q : Operator E | Q * Q = Q ∧ star Q = Q} :=
    (isClosed_eq (continuous_id.mul continuous_id) continuous_id).inter
      (isClosed_eq continuous_id.star continuous_id)
  have hp : IsStarProjection P := by
    rw [isStarProjection_iff]
    apply closure_minimal (t := {Q : Operator E | Q * Q = Q ∧ star Q = Q}) _ hc hP
    rintro _ ⟨S,_,rfl⟩
    exact ⟨S.isIdempotentElem_starProjection,isSelfAdjoint_starProjection S⟩
  obtain ⟨_,h⟩ := isStarProjection_iff_eq_starProjection_range.mp hp
  exact h

theorem range_in_grass {P : Operator E} (hP : P ∈ projectors A) :
    P.range ∈ grass A := by
  change P.range.starProjection ∈ projectors A
  rwa [← projector_range hP]

theorem projector_image (A : Set (Space E)) :
    (fun S : Space E => S.starProjection) '' grass A = projectors A := by
  ext P
  constructor
  · rintro ⟨S,hS,rfl⟩
    exact hS
  · intro h
    exact ⟨_,range_in_grass h,(projector_range h).symm⟩

theorem grass_idem (A : Set (Space E)) : grass (grass A) = grass A := by
  have he : projectors (grass A) = projectors A := by
    rw [projectors,projector_image,(projectors_compact A).isClosed.closure_eq]
  exact Set.ext (fun S => show S.starProjection ∈ projectors (grass A) ↔
    S.starProjection ∈ projectors A by rw [he])

lemma gap_loss (S T : Space E) (x : E) :
    |loss S x - loss T x| ≤ dist S.starProjection T.starProjection * ‖x‖ := by
  rw [loss_norm,loss_norm,dist_eq_norm]
  apply (abs_norm_sub_norm_le _ _).trans
  rw [sub_sub_sub_cancel_left,norm_sub_rev]
  exact (S.starProjection - T.starProjection).le_opNorm x

lemma gap_residual (W S T : Space E) :
    |‖residual W S‖ - ‖residual W T‖| ≤ dist S.starProjection T.starProjection := by
  refine (abs_norm_sub_norm_le (residual W S) (residual W T)).trans ?_
  apply ContinuousLinearMap.opNorm_le_of_unit_norm dist_nonneg
  intro x hx
  change ‖((x:E) - S.starProjection x) - ((x:E) - T.starProjection x)‖ ≤ _
  rw [sub_sub_sub_cancel_left,norm_sub_rev,dist_eq_norm]
  have hv := (S.starProjection - T.starProjection).le_opNorm (x:E)
  rw [show ‖(x:E)‖ = 1 from hx,mul_one] at hv
  exact hv

private lemma rank_le_near (h : dist S.starProjection T.starProjection < 1) :
    finrank ℝ S ≤ finrank ℝ T := by
  let L := T.orthogonalProjectionOnto.comp S.subtypeL
  apply LinearMap.finrank_le_finrank_of_injective (f := L.toLinearMap)
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  by_contra hn
  have h₀ : T.starProjection (x:E) = 0 := by
    change T.orthogonalProjectionOnto (x:E) = 0 at hx
    rw [Submodule.starProjection_apply,hx,Submodule.coe_zero]
  have he := (S.starProjection - T.starProjection).le_opNorm (x:E)
  change ‖S.starProjection x - T.starProjection x‖ ≤ _ at he
  rw [Submodule.starProjection_eq_self_iff.mpr x.property,
    h₀,sub_zero,← dist_eq_norm,show ‖(x:E)‖ = ‖x‖ by rfl] at he
  exact (not_lt_of_ge he) (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) h)

theorem same_rank_near (h : dist S.starProjection T.starProjection < 1) :
    finrank ℝ S = finrank ℝ T :=
  le_antisymm (rank_le_near h) (rank_le_near (by rwa [dist_comm]))

theorem grass_iff_same_rank :
    S ∈ grass A ↔ ∀ ε : ℝ, 0 < ε → ∃ T ∈ A, finrank ℝ T = finrank ℝ S ∧
      dist S.starProjection T.starProjection < ε := by
  change S.starProjection ∈ closure _ ↔ _
  rw [Metric.mem_closure_iff]
  constructor
  · intro h ε he
    obtain ⟨_,⟨T,hT,rfl⟩,h'⟩ := h (min ε 1) (lt_min he zero_lt_one)
    exact ⟨T,hT,(same_rank_near (lt_min_iff.mp h').2).symm,(lt_min_iff.mp h').1⟩
  · intro h ε he
    obtain ⟨T,hT,_,hd⟩ := h ε he
    exact ⟨_,⟨T,hT,rfl⟩,hd⟩

theorem grass_preserves_prefix (h : ∀ S ∈ A, V ≤ S) (hT : T ∈ grass A) : V ≤ T := by
  intro x hx
  rw [← Submodule.starProjection_eq_self_iff]
  have hc : Continuous (fun P : Operator E => P x) :=
    continuous_id.clm_apply continuous_const
  refine closure_minimal (t := {P : Operator E | P x = x}) ?_ (isClosed_eq hc continuous_const) hT
  rintro _ ⟨S,hS,rfl⟩
  exact Submodule.starProjection_eq_self_iff.mpr (h S hS hx)

end
end StructureCompetition.SharedReadout
