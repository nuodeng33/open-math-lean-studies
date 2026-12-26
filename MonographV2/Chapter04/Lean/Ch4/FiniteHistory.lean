import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith

/-! The finite-family version of the projection argument in Chapter 4.
The ranks of the readout spaces can differ. A linear functional marks
the top coefficient. Every prelimit space must allow that coefficient
to be nonzero. -/
namespace MultiplicationBudget.FiniteHistory
open Set Filter Topology Metric
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def projectors (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Set (E →L[ℝ] E) :=
  {P | (∀ x, P (P x) = P x) ∧ ∀ x y, ⟪P x,y⟫ = ⟪x,P y⟫}

def outputs (S : Set (E →L[ℝ] E)) : Set E := {x | ∃ P ∈ S, P x = x}

def exactReadouts (S : Set (E →L[ℝ] E)) (L : E →ₗ[ℝ] ℝ) := outputs S ∩ {x | L x ≠ 0}

theorem projectors_closed : IsClosed (projectors E) := by
  have he : projectors E =
      (⋂ x : E, {P : E →L[ℝ] E | P (P x) = P x}) ∩
      (⋂ x : E, ⋂ y : E, {P : E →L[ℝ] E | ⟪P x,y⟫ = ⟪x,P y⟫}) := by
    ext P
    simp [projectors]
  rw [he]
  have eval (x : E) : Continuous (fun P : E →L[ℝ] E => P x) :=
    continuous_id.clm_apply continuous_const
  exact (isClosed_iInter fun x => isClosed_eq (continuous_id.clm_apply (eval x)) (eval x)).inter
    (isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq ((eval x).inner continuous_const) (continuous_const.inner (eval y)))

theorem nearest {P : E →L[ℝ] E} (hP : P ∈ projectors E) (x : E)
    {y : E} (hy : P y = y) :
    ‖x-y‖^2 = ‖x-P x‖^2 + ‖P x-y‖^2 := by
  have ho : ⟪x-P x,P x-y⟫ = 0 := by
    rw [inner_sub_left,hP.2,map_sub,hP.1,hy,sub_self]
  have h := norm_add_sq_real (x-P x) (P x-y)
  rw [sub_add_sub_cancel,ho,mul_zero,add_zero] at h
  exact h

theorem energy {P : E →L[ℝ] E} (hP : P ∈ projectors E) (x : E) :
    ‖x‖^2 = ‖x-P x‖^2 + ‖P x‖^2 := by
  simpa using nearest hP x (map_zero P)

theorem output_closed {S : Set (E →L[ℝ] E)} (hs : IsCompact S) : IsClosed (outputs S) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hs
  let T := {z : S × E | z.1.val z.2 = z.2}
  have ht : IsClosed T :=
    isClosed_eq ((continuous_subtypeVal.comp continuous_fst).clm_apply continuous_snd) continuous_snd
  have h : Prod.snd '' T = outputs S := by
    ext x
    constructor
    · rintro ⟨⟨P,y⟩,hy,rfl⟩
      exact ⟨P,P.property,hy⟩
    rintro ⟨P,hP,hx⟩
    exact ⟨(⟨P,hP⟩,x),hx,rfl⟩
  rw [←h]
  exact isClosedMap_snd_of_compactSpace _ ht

theorem perturb {S : Set (E →L[ℝ] E)} {L : E →ₗ[ℝ] ℝ}
    (hL : ∀ P ∈ S, ∃ y, P y = y ∧ L y ≠ 0) :
    outputs S ⊆ closure (exactReadouts S L) := by
  rintro x ⟨P,hP,hx⟩
  by_cases h : L x = 0
  · obtain ⟨y,hy,hn⟩ := hL _ hP
    have hc : Continuous (fun t : ℝ => x + t • y) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have ht : Tendsto (fun t : ℝ => x+t • y) (𝓝[≠] 0) (𝓝 x) := by
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
    refine isClosed_closure.mem_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with t ht0
    have ht' : t ≠ 0 := ht0
    exact subset_closure ⟨⟨P,hP,by rw [map_add,map_smul,hx,hy]⟩,
      by simp [h,ht',hn]⟩
  exact subset_closure ⟨⟨P,hP,hx⟩,h⟩

variable [FiniteDimensional ℝ E]

theorem projectors_compact : IsCompact (projectors E) := by
  let := FiniteDimensional.proper ℝ (E →L[ℝ] E)
  refine (isCompact_closedBall (0 : E →L[ℝ] E) 1).of_isClosed_subset projectors_closed ?_
  intro P hP
  rw [mem_closedBall,dist_zero_right]
  refine P.opNorm_le_bound zero_le_one ?_
  intro x
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [energy hP x]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem closure_formula {S : Set (E →L[ℝ] E)} {L : E →ₗ[ℝ] ℝ}
    (hp : S ⊆ projectors E) (hL : ∀ P ∈ S, ∃ y, P y = y ∧ L y ≠ 0) :
    closure (exactReadouts S L) = outputs (closure S) := by
  have hsub := closure_minimal hp projectors_closed
  have hc := projectors_compact.of_isClosed_subset isClosed_closure hsub
  apply subset_antisymm
  · apply closure_minimal _ (output_closed hc)
    rintro x ⟨⟨P,hP,hx⟩,_⟩
    exact ⟨P,subset_closure hP,hx⟩
  rintro x ⟨P,hP,hx⟩
  have hv : Continuous (fun Q : E →L[ℝ] E => Q x) := continuous_id.clm_apply continuous_const
  have hm := mem_closure_image hv.continuousAt hP
  rw [hx] at hm
  refine closure_minimal ?_ isClosed_closure hm
  rintro _ ⟨Q,hQ,rfl⟩
  exact perturb hL ⟨Q,hQ,(hp hQ).1 x⟩

theorem finite_family {ι : Type*} [Finite ι] (S : ι → Set (E →L[ℝ] E)) (L : E →ₗ[ℝ] ℝ)
    (hs : (⋃ i, S i).Nonempty) (hp : ∀ i, S i ⊆ projectors E)
    (hL : ∀ i, ∀ P ∈ S i, ∃ y, P y = y ∧ L y ≠ 0) :
    closure (exactReadouts (⋃ i, S i) L) = outputs (⋃ i, closure (S i)) ∧
    ∀ x : E, ∃ P ∈ ⋃ i, closure (S i),
      (∀ Q ∈ ⋃ i, closure (S i), ‖Q x‖^2 ≤ ‖P x‖^2) ∧
      infDist x (closure (exactReadouts (⋃ i, S i) L))^2 = ‖x‖^2 - ‖P x‖^2 := by
  have hh : (⋃ i, S i) ⊆ projectors E := iUnion_subset hp
  have hem : ∀ P ∈ ⋃ i, S i, ∃ y, P y = y ∧ L y ≠ 0 := by
    rintro P hP
    obtain ⟨i,hi⟩ := mem_iUnion.mp hP
    exact hL i P hi
  rw [←closure_iUnion_of_finite S,closure_formula hh hem]
  refine ⟨rfl,fun x => ?_⟩
  have hsub := closure_minimal hh projectors_closed
  have hc := projectors_compact.of_isClosed_subset isClosed_closure hsub
  have hv : Continuous (fun P : E →L[ℝ] E => ‖P x‖^2) :=
    (continuous_id.clm_apply continuous_const).norm.pow _
  obtain ⟨P,hP,hmax⟩ := hc.exists_isMaxOn hs.closure hv.continuousOn
  have hy : P x ∈ outputs (closure (⋃ i, S i)) := ⟨P,hP,(hsub hP).1 x⟩
  have he : infDist x (outputs (closure (⋃ i, S i))) = dist x (P x) := by
    refine le_antisymm (infDist_le_dist_of_mem hy) ((le_infDist ⟨_,hy⟩).mpr ?_)
    rintro y ⟨Q,hQ,hyQ⟩
    rw [dist_eq_norm,dist_eq_norm]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have hk : ‖Q x‖^2 ≤ ‖P x‖^2 := hmax hQ
    linarith only [energy (hsub hP) x,energy (hsub hQ) x,
      nearest (hsub hQ) x hyQ,sq_nonneg ‖Q x - y‖,hk]
  refine ⟨P,hP,fun _ hQ => hmax hQ,?_⟩
  rw [he,dist_eq_norm,energy (hsub hP) x,add_sub_cancel_right]

#print axioms projectors
#print axioms outputs
#print axioms exactReadouts
#print axioms projectors_closed
#print axioms nearest
#print axioms energy
#print axioms output_closed
#print axioms perturb
#print axioms projectors_compact
#print axioms closure_formula
#print axioms finite_family
end
end MultiplicationBudget.FiniteHistory
