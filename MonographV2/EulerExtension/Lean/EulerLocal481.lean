import OriginalBound481
import Ch4.RelativeSection

/-! Images of the actual local point generators in the twisted obstruction
group. A B point can serve as the common base point, on either sheet. -/
namespace MultiplicationBudget.DropUnion.Twisted481.Euler
open CategoryTheory Set
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

theorem full_B_image (z : SheetSpace) (hz : z ∉ upperDrop)
    (hb : JoinedIn bFullBridgeReturn (basePlane z).val (bDivisorPhysicalArc 0)) :
    localTwisted z = ⊤ := by
  obtain ⟨_,_,levels,selected⟩ := actual_levels481
  let f := extendAt upperDrop 25 z hz ≫ projectTwisted
  have hr : localTwisted z = LinearMap.range f.hom := by
    rw [localTwisted,localImage,dite_eq_left hz]
  rw [eq_top_iff,hr]
  intro x _
  obtain ⟨v,rfl⟩ := actual_quotient_surjective x
  refine all_in_range (upper_filtration levels) projectTwisted f ?_ v
  intro w hw hn u
  obtain ⟨hout,p,_,hp,hfix⟩ := selected (basePlane w) hw
  rw [←hr]
  apply all_selected_le w z hz hb hout hp hfix
  rw [localTwisted,localImage,dite_eq_left hn]
  exact ⟨u,rfl⟩

def LocalSign (R : Plane) (a : twisted25) : Prop :=
  ∃ z : SheetSpace, basePlane z = R ∧ ∃ (hz : z ∉ upperDrop)
    (φ : OpenPartialHomeomorph SheetSpace SignModel) (hφ : z ∈ φ.source),
    let u := projectTwisted (extendAt upperDrop 25 z hz (signedPoint φ z hφ))
    a = u ∨ a = -u

def BPath (R : Plane) :=
  JoinedIn bFullBridgeReturn R.val (bDivisorPhysicalArc 0)

theorem B_has_path {p : E32} (hp : AlgebraicIndependent ℚ p) (R : Plane)
    (h : certifiedBZero p R) : BPath R := by
  obtain ⟨hfix,u,hu,_⟩ := h
  unfold BPath
  rw [←hu] at hfix ⊢
  exact bGenericIncident_reaches_same_bridge u hp hfix

theorem B_local_exists (R : Plane) (hb : BPath R) : ∃ a, LocalSign R a := by
  have hr : R.val ∈ bFullBridgeReturn := by
    obtain ⟨γ,h⟩ := hb
    exact γ.source ▸ h 0
  have ho : R.val ∈ BOrdinary := by
    obtain ⟨t,Q,hQ,he⟩ := hr
    rw [←he]
    exact affineSpaceProj_BOrdinary t (bCenteredBridgeReturn_exclusive hQ).1
  obtain ⟨C⟩ := bFullBridgeReturn_actual_chart R hr
  obtain ⟨z,hz⟩ := basePlane_surjective R
  have hd : z ∉ upperDrop := by
    have h : basePlane z ∉ lowerDrop := by
      rw [hz]
      exact fun hh => bOrdinary_not_drop ho hh.2
    exact h
  obtain ⟨e,he,hproj⟩ := basePlane_isCoveringMap.isLocalHomeomorph z
  have hf : z ∈ (e.trans (pivotHomeo C)).source := by
    refine ⟨he,?_⟩
    change e z ∈ (pivotHomeo C).source
    rw [←hproj,hz]
    exact pivotHomeo_mem C
  exact ⟨_,z,hz,hd,e.trans (pivotHomeo C),hf,Or.inl rfl⟩

theorem possible_generator :
    ∃ g : twisted25, g + g = 0 ∧ ∀ a : twisted25, a = 0 ∨ a = g := by
  obtain ⟨f,hf⟩ := actual_top_obstruction_group
  refine ⟨f 1,?_,?_⟩
  · rw [←map_add,show (1 : ZMod 2) + 1 = 0 by decide,map_zero]
  · intro a
    obtain ⟨k,rfl⟩ := hf a
    have h : k = 0 ∨ k = 1 := by revert k; decide
    rcases h with rfl|rfl
    · exact Or.inl (map_zero _)
    · exact Or.inr rfl

theorem B_local_eq {g : twisted25} (hg : g + g = 0)
    (gen : ∀ a : twisted25, a = 0 ∨ a = g)
    {R : Plane} (hb : BPath R) {a : twisted25} (ha : LocalSign R a) : a = g := by
  obtain ⟨z,rfl,hz,φ,hφ,hs⟩ := ha
  let f := extendAt upperDrop 25 z hz ≫ projectTwisted
  have hv : g ∈ localTwisted z := by rw [full_B_image z hz hb]; trivial
  rw [localTwisted,localImage,dite_eq_left hz] at hv
  obtain ⟨u,hu⟩ := hv
  obtain ⟨n,rfl⟩ := signedPoint_generates φ z hφ u
  change f (n • signedPoint φ z hφ) = g at hu
  rw [map_zsmul] at hu
  have eq : f (signedPoint φ z hφ) = g := by
    rcases gen (f (signedPoint φ z hφ)) with h|h
    · rw [h,zsmul_zero] at hu
      exact h.trans hu
    · exact h
  change a = f (signedPoint φ z hφ) ∨ a = -f (signedPoint φ z hφ) at hs
  rw [eq,neg_eq_of_add_eq_zero_right hg] at hs
  exact hs.elim id id

#print axioms full_B_image
#print axioms B_local_exists
#print axioms B_local_eq
end
end MultiplicationBudget.DropUnion.Twisted481.Euler
