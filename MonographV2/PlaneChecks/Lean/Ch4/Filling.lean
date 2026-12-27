import Prop47OriginalConclusion
import Ch4.FillingCoverage
import Ch4.GenericB

/-! Either test forces an odd generic B count. -/
namespace MultiplicationBudget.DropUnion
open Set Topology CategoryTheory AlgebraicTopology
noncomputable section
set_option maxRecDepth 1800

/-- Both maps use the same rotation at each plane. Projecting a rotated
frame gives exactly the rotated plane. Compactness supplies one positive
lower bound for the denominator throughout the actual union. -/
def CompatibleRotation (u : Mat33 → E32) : Prop :=
  (∃ δ : ℝ, 0 < δ ∧ ∀ P ∈ OmegaUnion,
    δ ≤ 1 + dot33 (u P) e32 ∧ u P ≠ -e32 ∧ rodriguez (u P) e32 (u P) = e32) ∧
  (let Ψ : Mat33 → Mat33 := fun P =>
      matMul33 (matMul33 (rodriguezMat (u P) e32) P) (matTr33 (rodriguezMat (u P) e32))
   let Φ : (Fin 8 → E32) → (Fin 8 → E32) := fun F i => rodriguez (u (projOfFrame F)) e32 (F i)
   (ContinuousOn Ψ OmegaUnion ∧ (∀ P ∈ OmegaUnion, Ψ P ∈ Gr8Pi31) ∧
     (∀ P ∈ OmegaUnion, P ∈ Gr8Pi31 → Ψ P = P)) ∧
   (ContinuousOn Φ OmegaHatUnion ∧ (∀ F ∈ OmegaHatUnion, IsFrame8Pi31 (Φ F)) ∧
     (∀ F ∈ OmegaHatUnion, (∀ i : Fin 8, inPi31 (F i)) → Φ F = F)) ∧
   ∀ F, projOfFrame (Φ F) = Ψ (projOfFrame F))

theorem compatible_rotation_of_section {u : Mat33 → E32} (hc : ContinuousOn u OmegaUnion)
    (hu : ∀ P ∈ OmegaUnion, normSq33 (u P) = 1)
    (hp : ∀ P ∈ OmegaUnion, matVec33 P (u P) = 0)
    (hD : ∀ P ∈ OmegaUnion, P ∈ Gr8Pi31 → u P = e32) : CompatibleRotation u := by
  let v : (Fin 8 → E32) → E32 := fun F => u (projOfFrame F)
  have hvc : ContinuousOn v OmegaHatUnion :=
    hc.comp cont_projOfFrame.continuousOn (fun _ hF => hF.2)
  have hvu : ∀ F ∈ OmegaHatUnion, normSq33 (v F) = 1 := fun _ hF => hu _ hF.2
  have hvp : ∀ F ∈ OmegaHatUnion, ∀ i : Fin 8, dot33 (v F) (F i) = 0 := by
    intro F hF i
    exact ((matVec33_projOfFrame_eq_zero_iff hF.1 (v F)).mp (hp _ hF.2))
      (F i) (Submodule.subset_span ⟨i,rfl⟩)
  have hvD : ∀ F ∈ OmegaHatUnion, (∀ i : Fin 8, inPi31 (F i)) → v F = e32 :=
    fun F hF hpi => hD _ hF.2 ⟨F,⟨hF.1,hpi⟩,rfl⟩
  have hden (P : Mat33) (hP : P ∈ OmegaUnion) : 0 < 1 + dot33 (u P) e32 := by
    obtain ⟨F,hF,rfl⟩ := OmegaUnion_subset_Gr8 hP
    exact perp_section_one_add_dot_pos hvu hvp hvD F ⟨hF,hP⟩
  have hcont : ContinuousOn (fun P => 1 + dot33 (u P) e32) OmegaUnion := by
    simp only [dot33_e32_right]
    exact continuousOn_const.add ((continuous_apply _).comp_continuousOn hc)
  obtain ⟨Q,hQ,hmin⟩ := isCompact_OmegaUnion.exists_isMinOn OmegaUnion_nonempty hcont
  refine ⟨⟨_,hden Q hQ,?_⟩,
    shortest_rotation_grassmann_retraction OmegaUnion_subset_Gr8 hc hu hp hD,
    shortest_rotation_stiefel_retraction (Ω_hat := OmegaHatUnion) (fun _ hF => hF.1)
      hvc hvu hvp hvD,
    fun F => projOfFrame_rodriguez (u (projOfFrame F)) e32 F⟩
  intro P hP
  have hd := hden P hP
  refine ⟨hmin hP,?_,?_⟩
  · intro he
    rw [he,dot33_e32_right,Pi.neg_apply] at hd
    simp [e32,ebasis] at hd
  have hdot : dot33 (u P) (u P) = 1 := hu P hP
  rw [rodriguez,dot33_add_left,hdot,dot33_comm e32 (u P),div_self hd.ne',
    one_smul,mul_one,two_smul ℝ e32]
  abel

#print axioms CompatibleRotation
#print axioms compatible_rotation_of_section

theorem even_B_compatible_rotation (hEven : Even OrderedB.N) :
    ∃ u : Mat33 → E32, ContinuousOn u OmegaUnion ∧
      (∀ P ∈ OmegaUnion, normSq33 (u P) = 1) ∧
      (∀ P ∈ OmegaUnion, matVec33 P (u P) = 0) ∧
      (∀ P ∈ OmegaUnion, P ∈ Gr8Pi31 → u P = e32) ∧ CompatibleRotation u := by
  obtain ⟨⟨u,hc,hu,hp,hD⟩,_⟩ := actual_grassmann_stiefel_retractions_if_B_even hEven
  exact ⟨u,hc,hu,hp,hD,compatible_rotation_of_section hc hu hp hD⟩

#print axioms even_B_compatible_rotation

theorem conditional_filling (h : FramedBounds ∨ UnframedBounds) :
    FullCoverage ∧ Odd OrderedB.N := by
  rw [fullCoverage_iff_actual]
  rcases h with h|⟨F,hc,hΩ,hB⟩
  · obtain ⟨x,hx,hfill⟩ := framed_iff.mp h
    exact ⟨prop47_original_framed_closed_dominant x hx hfill,
      prop47_original_framed_filling_odd_B x hx hfill⟩
  exact ⟨prop47_original_unframed_closed_dominant F hc hΩ hB,
    prop47_original_filling_odd_B F hc hΩ hB⟩

theorem filling_forces_actual_counts (h : FramedBounds ∨ UnframedBounds) :
    FullCoverage ∧ OddComplexDegree ∧ CommonOddCounts := by
  obtain ⟨full,hN⟩ := conditional_filling h
  exact ⟨full,odd_complex_degree_iff.mpr hN,common_odd_counts_iff.mpr hN⟩

theorem even_obstruction (h : Even OrderedB.N) : ¬FramedBounds ∧ ¬UnframedBounds := by
  apply not_or.mp
  exact fun hfill => (Nat.not_even_iff_odd.mpr (conditional_filling hfill).2) h

/-- In the positive-leading region the target can be chosen in every
neighborhood, simultaneously avoiding the frontiers of all three families. -/
def GenericPlaneTargets : Set E32 :=
  {p | 0 < p (Fin.last 32) ∧ AlgebraicIndependent ℚ p ∧
    p ∉ closure (outputCone actualFrontierUnion)}

theorem generic_plane_targets_dense :
    {p : E32 | 0 < p (Fin.last 32)} ⊆ closure GenericPlaneTargets := by
  intro x hx
  apply mem_closure_iff.mpr
  intro U hU hxu
  let S := U ∩ {p : E32 | 0 < p (Fin.last 32)}
  have hS : IsOpen S := hU.inter (isOpen_lt continuous_const (continuous_apply (Fin.last 32)))
  let T := S ∩ (closure (outputCone actualFrontierUnion))ᶜ
  have ht : IsOpen T := hS.inter isClosed_closure.isOpen_compl
  have hn : T.Nonempty := by
    by_contra he
    have hsub : S ⊆ closure (outputCone actualFrontierUnion) := by
      intro p hp
      by_contra h
      exact he ⟨p,hp,h⟩
    have hh : x ∈ interior (closure (outputCone actualFrontierUnion)) :=
      interior_maximal hsub hS ⟨hxu,hx⟩
    rw [actual_frontier_generic_target.1] at hh
    exact hh
  obtain ⟨p,⟨⟨hp,hpos⟩,hout⟩,hi⟩ :=
    dense_iff_inter_open.mp OrderedB.independent_dense T ht hn
  exact ⟨p,hp,hpos,hi,hout⟩

/-- Count the actual limiting B planes through p, without ordering a
basis of each plane or counting multiple normalized labels. -/
abbrev BPlanesThrough (p : E32) := {P : Mat33 // P ∈ OmegaB ∧ matVec33 P p = p}

theorem generic_physical_B_count {p : E32} (h : p ∈ GenericPlaneTargets) :
    (∀ P : BPlanesThrough p, P.val ∈ ActualSpacesB) ∧
    Nonempty (ReflectionB.Fiber p ≃ BPlanesThrough p) ∧
    Finite (BPlanesThrough p) ∧ Finite (ReflectionB.Fiber (ReflectionB.up p)) ∧
    Nat.card (ReflectionB.Fiber (ReflectionB.up p)) = OrderedB.N ∧
    Nat.card (BPlanesThrough p) % 2 = OrderedB.N % 2 := by
  obtain ⟨hp,hi,hout⟩ := h
  have hact (P : BPlanesThrough p) : P.val ∈ ActualSpacesB := by
    by_contra hnot
    exact hout (subset_closure ⟨P.val,Or.inl (Or.inr ⟨P.property.1,hnot⟩),P.property.2⟩)
  have hz (P : Mat33) (hP : P ∈ OmegaB) :
      collarSection p P = 0 ↔ matVec33 P p = p :=
    (collarSection_zero_iff hp (OmegaB_subset_Gr8 hP)).1
  obtain ⟨f⟩ := orderedB_compact_zero_equiv hp hi
    (fun P hP hh => hact ⟨P,hP,(hz P hP).mp hh⟩)
  let g : {P : Mat33 // P ∈ OmegaB ∧ collarSection p P = 0} ≃ BPlanesThrough p :=
    { toFun := fun P => ⟨P.val,P.property.1,(hz _ P.property.1).mp P.property.2⟩
      invFun := fun P => ⟨P.val,P.property.1,(hz _ P.property.1).mpr P.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e := f.trans g
  obtain ⟨hc,hr,he,hpar⟩ := ReflectionB.actual_counts hi
  let : Finite (ReflectionB.Fiber p) := hr
  refine ⟨hact,⟨e⟩,Finite.of_injective e.symm e.symm.injective,hc,he,?_⟩
  rw [←Nat.card_congr e]
  exact hpar

theorem filling_forces_odd_B_planes (h : FramedBounds ∨ UnframedBounds)
    {p : E32} (hp : p ∈ GenericPlaneTargets) :
    Odd (Nat.card (BPlanesThrough p)) ∧
    Odd (Nat.card (ReflectionB.Fiber (ReflectionB.up p))) := by
  obtain ⟨_,_,_,_,he,hpar⟩ := generic_physical_B_count hp
  have ho := (conditional_filling h).2
  rw [he]
  refine ⟨Nat.not_even_iff_odd.mp ?_,ho⟩
  intro hev
  exact (Nat.not_even_iff_odd.mpr ho) (Nat.even_iff.mpr (hpar.symm.trans (Nat.even_iff.mp hev)))

#print axioms GenericPlaneTargets
#print axioms generic_plane_targets_dense
#print axioms BPlanesThrough
#print axioms generic_physical_B_count
#print axioms filling_forces_odd_B_planes

#print axioms conditional_filling
#print axioms filling_forces_actual_counts
#print axioms even_obstruction
end
end MultiplicationBudget.DropUnion
