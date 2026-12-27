import Ch4.DeletePairs
import Ch4Geom.L019

/-! Chapter 4 §4.7. A direct version of cancellation on the compactified
space union. Prescribe which zeros should survive, retaining the original
transverse germs at all of them. -/
namespace MultiplicationBudget.DropUnion
open Set Filter Topology
noncomputable section

def certifiedBZero (p : Point33) (R : FlatActualUnionPoint) : Prop :=
  matVec33 R.val p = p ∧ ∃ u : GatePoint25,
    normProj25 .product20 u = R.val ∧ AlgebraicIndependent ℚ u ∧
    normResidual25 .product20 p u = 0 ∧
    ∃ A : GatePoint25 ≃L[ℝ] (Nonpivot25 .product20 → ℝ),
      HasStrictFDerivAt (normResidual25 .product20 p) A.toContinuousLinearMap u

def prescribedZeros (p : Point33) (F : Finset FlatActualUnionPoint) : Prop :=
  (∀ R ∈ F, certifiedBZero p R) ∧
    ∃ w : FlatActualUnionPoint → E32, Continuous w ∧
      (∀ R, matVec33 R.val (w R) = 0) ∧
      (∀ R, R.val ∈ Gr8Pi31 → w R = e32) ∧
      (∀ R, w R = 0 ↔ R ∈ F) ∧
      (∀ R ∈ F, w =ᶠ[𝓝 R] fun S => collarSection p S.val)

theorem erase_preserving_germs {p : Point33} (hp : 0 < p (Fin.last 32))
    (hi : AlgebraicIndependent ℚ p) {A F : Finset FlatActualUnionPoint}
    (ha : A ⊆ F) (hc : F.card % 2 = A.card % 2)
    (hF : prescribedZeros p F) : prescribedZeros p A := by
  apply keep_prescribed_subset (prescribedZeros p) _ ha hc hF
  intro S H X Y hxy hx hy he hs
  obtain ⟨hrep,w,hw,hperp,hD,hzero,hgerm⟩ := hs
  have hxf := (he X).mpr (Or.inr (Or.inl rfl))
  have hyf := (he Y).mpr (Or.inr (Or.inr rfl))
  obtain ⟨hfixX,u,hu,_⟩ := hrep X hxf
  obtain ⟨hfixY,v,hv,_⟩ := hrep Y hyf
  exact ⟨fun R h => hrep R ((he R).mpr (Or.inl h)),
    erase_actual_B_pair p hp hi (H : Set FlatActualUnionPoint) H.finite_toSet
      X Y hxy hx hy u v hu hv w hw hperp hD
      (fun R => (hzero R).trans (he R)) (fun R h => hgerm R ((he R).mpr h))
      hfixX hfixY⟩

theorem actual_zero_family :
    ∃ (p : Point33) (F : Finset FlatActualUnionPoint),
      0 < p (Fin.last 32) ∧ AlgebraicIndependent ℚ p ∧
      p ∉ closure (outputCone actualFrontierUnion) ∧
      (∀ R, R ∈ F ↔ collarSection p R.val = 0 ∧ R.val ∈ OmegaB) ∧
      F.card % 2 = OrderedB.N % 2 ∧ prescribedZeros p F := by
  classical
  obtain ⟨p,w,hp,hi,ho,hw,hperp,hD,hF,hzero,hgerm,hrep⟩ := actual_collar_reduce_to_B
  let F := hF.toFinset
  have hFmem (R : FlatActualUnionPoint) : R ∈ F ↔ w R = 0 := by
    change R ∈ hF.toFinset ↔ _
    rw [Set.Finite.mem_toFinset]
    rfl
  have hf (R : FlatActualUnionPoint) : R ∈ F ↔ collarSection p R.val=0 ∧ R.val∈OmegaB :=
    (hFmem R).trans (hzero R)
  have hfront : ∀ P ∈ OmegaB, collarSection p P = 0 → P ∈ ActualSpacesB := by
    intro P hP hz
    let R : FlatActualUnionPoint := ⟨P,Or.inl (Or.inr hP)⟩
    obtain ⟨u,hu,_⟩ := hrep R ((hzero R).mpr ⟨hz,hP⟩)
    change R.val ∈ ActualSpacesB
    rw [←hu]
    exact bNormProj_actual u
  let E : (F : Set FlatActualUnionPoint) ≃ {P : Mat33 // P ∈ OmegaB ∧ collarSection p P=0} :=
    { toFun := fun R => ⟨R.val.val,((hf R.val).mp R.property).symm⟩
      invFun := fun P => ⟨⟨P.val,Or.inl (Or.inr P.property.1)⟩,(hf _).mpr P.property.symm⟩
      left_inv := by intro R;apply Subtype.ext;apply Subtype.ext;rfl
      right_inv := by intro P;apply Subtype.ext;rfl }
  have he : Even F.card ↔ Even OrderedB.N := by
    rw [←Set.ncard_coe_finset,←Nat.card_coe_set_eq,Nat.card_congr E]
    exact orderedB_actual_compact_parity hp hi hfront
  rw [Nat.even_iff,Nat.even_iff] at he
  refine ⟨p,F,hp,hi,ho,hf,by omega,?_,w,hw,hperp,hD,fun R => (hFmem R).symm,
    fun R hr => hgerm R ((hFmem R).mp hr)⟩
  intro R hr
  refine ⟨?_,hrep R ((hFmem R).mp hr)⟩
  exact ((collarSection_zero_iff hp (OmegaUnion_subset_Gr8 R.property)).1).mp
    ((hf R).mp hr).1

/-- No parity assumption. Any subfamily of the required parity may be
kept. In particular there is a section with exactly N mod 2 transverse
zeros, without assigning a numerical value to the generic degree. -/
theorem relative_section_reduction :
    ∃ (p : Point33) (F : Finset FlatActualUnionPoint),
      0 < p (Fin.last 32) ∧ AlgebraicIndependent ℚ p ∧
      p ∉ closure (outputCone actualFrontierUnion) ∧
      (∀ R, R ∈ F ↔ collarSection p R.val = 0 ∧ R.val ∈ OmegaB) ∧
      F.card % 2 = OrderedB.N % 2 ∧
      (∀ A ⊆ F, A.card % 2 = OrderedB.N % 2 → prescribedZeros p A) ∧
      ∃ A ⊆ F, A.card = OrderedB.N % 2 ∧ prescribedZeros p A := by
  obtain ⟨p,F,hp,hi,ho,hf,hc,hF⟩ := actual_zero_family
  have h (A : Finset FlatActualUnionPoint) (ha : A ⊆ F) (he : A.card % 2 = OrderedB.N % 2) :=
    erase_preserving_germs hp hi ha (hc.trans he.symm) hF
  obtain ⟨A,ha,hsize⟩ := Finset.exists_subset_card_eq
    (show OrderedB.N % 2 ≤ F.card by omega)
  exact ⟨p,F,hp,hi,ho,hf,hc,h,A,ha,hsize,h A ha (by omega)⟩

#print axioms certifiedBZero
#print axioms prescribedZeros
#print axioms erase_preserving_germs
#print axioms actual_zero_family
#print axioms relative_section_reduction
end
end MultiplicationBudget.DropUnion
