import Track481
import PhysicalEdge481

/-! The A and C local classes vanish in the original twisted relative group. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open Set
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 2400

theorem tracked_edge {R : Mat33} (h : EscapedPlane R) : chartedPoint R := by
  obtain ⟨P, hp, he⟩ := h
  exact ⟨P, hp, Or.inl he⟩

theorem tracked_A {R : Mat33} (h : R ∈ aActualChartedFiniteLocus) : chartedPoint R := by
  obtain ⟨hA, hn, _⟩ := aActualChartedFiniteLocus_guard h
  let Q : Plane := ⟨R, Or.inl (Or.inl hA)⟩
  exact ⟨Q, rfl, Or.inr ⟨fun hd => hn hd.2, actualA_charted_locus_pivot_chart Q h⟩⟩

theorem tracked_C {R : Mat33} (h : R ∈ cActualChartedFiniteLocus) : chartedPoint R := by
  obtain ⟨hC, hn, _⟩ := cActualChartedFiniteLocus_guard h
  let Q : Plane := ⟨R, Or.inr hC⟩
  exact ⟨Q, rfl, Or.inr ⟨fun hd => hn hd.2, actualC_charted_locus_pivot_chart Q h⟩⟩

theorem vanishes_at_edge (z : SheetSpace) (he : EscapedPlane (basePlane z).val) :
    localTwisted z = ⊥ := by
  obtain ⟨P, hp, he⟩ := he
  have heq : P = basePlane z := Subtype.ext hp
  rw [heq] at he
  exact (lift_escapes basePlane_isCoveringMap he).image_zero projectTwisted

theorem vanishes_toward_edge (z : SheetSpace) {e : Mat33} (he : EscapedPlane e)
    {S : Set Mat33} (hS : ∀ {R}, R ∈ S → chartedPoint R)
    (h : JoinedIn (S ∪ {e}) (basePlane z).val e) :
    localTwisted z = ⊥ := by
  have hs : S ∪ {e} ⊆ {P | chartedPoint P} := by
    rintro P (hp|hp)
    · exact hS hp
    · obtain rfl : P = e := hp
      exact tracked_edge he
  obtain ⟨w, hw, eq⟩ := localTwisted_path z e (h.mono hs)
  rw [eq]
  apply vanishes_at_edge
  rw [hw]
  exact he

theorem local_A_zero (z : SheetSpace) (u : Fin 25 → ℝ) {p : E32}
    (hp : AlgebraicIndependent ℚ p) (h : matVec33 (basePlane z).val p = p)
    (hu : normProj25 .square16 u = (basePlane z).val) : localTwisted z = ⊥ := by
  rw [← hu] at h
  have hpath := (actualA_generic_incident_charted_free_path u hp h).2.2.1
  rw [hu] at hpath
  exact vanishes_toward_edge z (freeA u hp h) (S := aActualChartedFiniteLocus)
    (fun {_} hR => tracked_A hR) hpath

theorem local_C_zero (z : SheetSpace) (u : Fin 25 → ℝ) {p : E32}
    (hp : AlgebraicIndependent ℚ p) (h : matVec33 (basePlane z).val p = p)
    (hu : normProj25 .product24 u = (basePlane z).val) : localTwisted z = ⊥ := by
  rw [← hu] at h
  have hpath := (actualC_generic_incident_charted_free_path u hp h).2.2.1
  rw [hu] at hpath
  exact vanishes_toward_edge z (freeC u hp h) (S := cActualChartedFiniteLocus)
    (fun {_} hR => tracked_C hR) hpath

#print axioms tracked_edge
#print axioms tracked_A
#print axioms tracked_C
#print axioms vanishes_at_edge
#print axioms vanishes_toward_edge
#print axioms local_A_zero
#print axioms local_C_zero
end
end MultiplicationBudget.DropUnion.Twisted481
