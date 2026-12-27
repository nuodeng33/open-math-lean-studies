import Track481
import Twin481
import Ch4Geom.L007

/-! Every selected B point reaches the same bridge. The initial sheet
need not agree with the chosen lift at the end of the path. -/
namespace MultiplicationBudget.DropUnion.Twisted481
noncomputable section
set_option maxRecDepth 2200
set_option maxHeartbeats 650000

theorem tracked_B {P : Mat33} (h : P ∈ bFullBridgeReturn) : chartedPoint P := by
  have ho : P ∈ BOrdinary := by
    obtain ⟨t, Q, hQ, rfl⟩ := h
    exact affineSpaceProj_BOrdinary t (bCenteredBridgeReturn_exclusive hQ).1
  let Q : Plane := ⟨P, Or.inl (Or.inr ho.1)⟩
  exact ⟨Q, rfl, Or.inr ⟨fun hd => bOrdinary_not_drop ho hd.2,
    bFullBridgeReturn_actual_chart Q h⟩⟩

theorem local_B_le (w z : SheetSpace)
    (hz : z ∉ upperDrop)
    (hb : JoinedIn bFullBridgeReturn (basePlane z).val (bDivisorPhysicalArc 0))
    (u : Fin 25 → ℝ) {p : E32} (hp : AlgebraicIndependent ℚ p)
    (h : matVec33 (basePlane w).val p = p)
    (hu : normProj25 .product20 u = (basePlane w).val) :
    localTwisted w ≤ localTwisted z := by
  rw [← hu] at h
  have h1 := bGenericIncident_reaches_same_bridge u hp h
  rw [hu] at h1
  obtain ⟨v, hv, he⟩ := localTwisted_path w (basePlane z).val
    ((h1.trans hb.symm).mono fun _ hP => tracked_B hP)
  rw [he]
  exact localTwisted_same_base (Subtype.ext hv) hz

#print axioms tracked_B
#print axioms local_B_le
end
end MultiplicationBudget.DropUnion.Twisted481
