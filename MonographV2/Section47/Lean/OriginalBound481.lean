import OriginalComparison481
import ActualZeros481
import Bridge481
import SeamLift481
import ActualSeam481

/-! The twisted top obstruction group of the actual compact union is a quotient
of ℤ/2. Neither the existence of a filling nor any degree parity is assumed. -/
namespace MultiplicationBudget.DropUnion.Twisted481
noncomputable section
set_option maxRecDepth 2300
set_option maxHeartbeats 1000000

theorem all_selected_le (w z : SheetSpace)
    (hz : z ∉ upperDrop)
    (hb : JoinedIn bFullBridgeReturn (basePlane z).val (bDivisorPhysicalArc 0))
    (hout : (basePlane w).val ∉ actualFrontierUnion) {p : E32}
    (hp : AlgebraicIndependent ℚ p)
    (hfix : matVec33 (basePlane w).val p = p) :
    localTwisted w ≤ localTwisted z := by
  rcases (basePlane w).property with (hA|hB)|hC
  · have h : (basePlane w).val ∈ ActualSpacesA :=
      Classical.byContradiction fun he => hout (Or.inl (Or.inl ⟨hA, he⟩))
    obtain ⟨u, hu⟩ := actualSpaces_subset_range_normProj25 .square16 h
    rw [local_A_zero w u hp hfix hu]
    exact bot_le
  · have h : (basePlane w).val ∈ ActualSpacesB :=
      Classical.byContradiction fun he => hout (Or.inl (Or.inr ⟨hB, he⟩))
    obtain ⟨u, hu⟩ := actualSpaces_subset_range_normProj25 .product20 h
    exact local_B_le w z hz hb u hp hfix hu
  · have h : (basePlane w).val ∈ ActualSpacesC :=
      Classical.byContradiction fun he => hout (Or.inr ⟨hC, he⟩)
    obtain ⟨u, hu⟩ := actualSpaces_subset_range_normProj25 .product24 h
    rw [local_C_zero w u hp hfix hu]
    exact bot_le

theorem actual_top_obstruction_group :
    ∃ f : ZMod 2 →+ twisted25, Function.Surjective f := by
  obtain ⟨x, hx, hcross⟩ := actual_seam481
  obtain ⟨z, g, hz, hoff, hg, hgen⟩ := seam_generator hcross
  rw [← hz] at hx
  obtain ⟨_, _, levels, selected⟩ := actual_levels481
  apply bound_from_selected levels g hg
  intro w hw
  obtain ⟨hout, p, _, hp, hfix⟩ := selected (basePlane w) hw
  exact (all_selected_le w z hoff hx hout hp hfix).trans hgen

theorem original_bound : originalBound := actual_top_obstruction_group

#print axioms all_selected_le
#print axioms actual_top_obstruction_group
#print axioms original_bound
end
end MultiplicationBudget.DropUnion.Twisted481
