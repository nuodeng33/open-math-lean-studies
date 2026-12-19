module

public import DiscreteKKT
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace
namespace Dictionary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}

namespace Samples
open scoped Classical

theorem invert {α : Type*} [DecidableEq α] (J M : Finset α) :
    (∑ K ∈ J.powerset, (-1 : ℝ) ^ (J.card - K.card) * (if M ⊆ K then 1 else 0)) =
      (if M = J then 1 else 0) := by
  induction J using Finset.induction_on generalizing M with
  | empty => simp only [Finset.powerset_empty, Finset.sum_singleton]; simp
  | @insert i J hi ih =>
    rw [Finset.sum_powerset_insert hi,Finset.card_insert_of_notMem hi]
    have hA : (∑ K ∈ J.powerset, (-1 : ℝ) ^ (J.card + 1 - K.card) *
        (if M ⊆ K then 1 else 0)) = -(if M = J then 1 else 0 : ℝ) := by
      rw [← ih M,← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro K hk
      have hle := Finset.card_le_card (Finset.mem_powerset.mp hk)
      rw [show J.card + 1 - K.card = J.card - K.card + 1 by omega,pow_succ]
      ring
    have hB : (∑ K ∈ J.powerset, (-1 : ℝ) ^ (J.card + 1 - (insert i K).card) *
        (if M ⊆ insert i K then 1 else 0)) = (if M.erase i = J then 1 else 0 : ℝ) := by
      rw [← ih (M.erase i)]
      apply Finset.sum_congr rfl
      intro K hk
      have hnot : i ∉ K := fun h => hi (Finset.mem_powerset.mp hk h)
      simp [Finset.card_insert_of_notMem hnot, Finset.subset_insert_iff]
    rw [hA,hB]
    by_cases h : i ∈ M
    · have hn : M ≠ J := fun e => hi (e ▸ h)
      have he : M.erase i = J ↔ M = insert i J :=
        ⟨fun he => by rw [← he, Finset.insert_erase h],
          fun he => by rw [he,Finset.erase_insert hi]⟩
      simp [hn,he]
    · have hn : M ≠ insert i J := fun h' => h (h'.symm ▸ Finset.mem_insert_self _ _)
      simp [hn,Finset.erase_eq_of_notMem h]

variable {A J K : Finset (Dir E)} {N : ℕ}

def seen (lam : ℝ) (A : Finset (Dir E)) (X : Fin N → E) :=
  A.filter fun u => ∃ i, X i ∈ ray lam u

def allowed (lam : ℝ) (K : Finset (Dir E)) :=
  {x : E | ‖x‖ ≤ lam} ∪ ⋃ u ∈ K, ray lam u

theorem member_allowed {x : E} : x ∈ allowed lam K ↔
    (lam < ‖x‖ → ∃ u ∈ K, (u:E) = direction x) := by
  simp only [allowed,mem_union,mem_setOf_eq,mem_iUnion,ray]
  constructor
  · rintro (hx|⟨u,hu,_,he⟩) h
    · exact (h.not_ge hx).elim
    exact ⟨u,hu,he⟩
  intro h
  rcases le_or_gt ‖x‖ lam with hx|hx
  · exact .inl hx
  obtain ⟨u,hu,he⟩ := h hx
  exact .inr ⟨u,hu,hx,he⟩

theorem allowed_iff {X : Fin N → E} (hx : ∀ i, X i ∈ allowed lam A) :
    (∀ i, X i ∈ allowed lam K) ↔ seen lam A X ⊆ K := by
  constructor
  · intro h u hu
    obtain ⟨_,i,hi,he⟩ := Finset.mem_filter.mp hu
    obtain ⟨v,hv,hv'⟩ := member_allowed.mp (h i) hi
    rw [show u = v from Subtype.ext (he.trans hv'.symm)]
    exact hv
  intro h i
  apply member_allowed.mpr
  intro hi
  obtain ⟨u,hu,he⟩ := member_allowed.mp (hx i) hi
  exact ⟨u,h (Finset.mem_filter.mpr ⟨hu,i,hi,he⟩),he⟩

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

theorem allowed_meas (hl : 0 < lam) (K : Finset (Dir E)) : MeasurableSet (allowed lam K) :=
  (isClosed_le continuous_norm continuous_const).measurableSet.union
    (Finset.measurableSet_biUnion _ fun u _ => ray_measurable hl u)

theorem seen_meas (hl : 0 < lam) (N : ℕ) (A J : Finset (Dir E)) :
    MeasurableSet {X : Fin N → E | seen lam A X = J} := by
  have he : {X : Fin N → E | seen lam A X = J} =
      {X | ∀ u ∈ A ∪ J, u ∈ seen lam A X ↔ u ∈ J} := by
    ext X
    simp only [mem_setOf_eq]
    constructor
    · intro h u _
      rw [h]
    intro h
    ext u
    by_cases hu : u ∈ A ∪ J
    · exact h u hu
    simp only [Finset.mem_union,not_or] at hu
    simp [seen,hu.1,hu.2]
  have hm (u : Dir E) : MeasurableSet {X : Fin N → E | u ∈ seen lam A X} := by
    by_cases hu : u ∈ A
    · simp only [seen,Finset.mem_filter,hu,true_and,setOf_exists]
      exact MeasurableSet.iUnion fun i => (measurable_pi_apply i) (ray_measurable hl u)
    simp [seen,hu]
  have he' : {X : Fin N → E | seen lam A X = J} =
      ⋂ u ∈ A ∪ J, {X | u ∈ seen lam A X ↔ u ∈ J} := by
    rw [he]
    ext x; simp
  rw [he']
  apply Finset.measurableSet_biInter
  intro u _
  by_cases hu : u ∈ J
  · simp [hu,hm u]
  simp only [hu,iff_false]
  exact (hm u).compl

theorem allowed_mass [IsFiniteMeasure μ] (hl : 0 < lam) (K : Finset (Dir E)) :
    μ.real (allowed lam K) = μ.real {x | ‖x‖ ≤ lam} + ∑ u ∈ K, μ.real (ray lam u) := by
  have hd : (↑K : Set (Dir E)).PairwiseDisjoint (ray lam) := by
    intro u _ v _ hn
    exact Set.disjoint_left.mpr fun x hx hy => hn (Subtype.ext (hx.2.trans hy.2.symm))
  have hs : Disjoint {x : E | ‖x‖ ≤ lam} (⋃ u ∈ K, ray lam u) := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨u,_,hu⟩ := mem_iUnion₂.mp hy
    exact hu.1.not_ge hx
  rw [allowed,measureReal_union hs (K.measurableSet_biUnion fun u _ => ray_measurable hl u)
      (measure_ne_top μ _) (measure_ne_top μ _),
    measureReal_biUnion_finset hd (fun u _ => ray_measurable hl u) (fun _ _ => measure_ne_top μ _)]

#print axioms invert
#print axioms seen_meas
end Samples
end Dictionary
