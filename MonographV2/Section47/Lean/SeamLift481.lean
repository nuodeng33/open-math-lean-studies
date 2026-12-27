import Double481
import OrientSheet481
import Track481

/-! Lift the two connected parts of the seam into a single sheet.
Their common endpoints are unchanged by changing the local coordinates. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open Set Topology
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 2200

theorem lift_piece
    (e : OpenPartialHomeomorph SheetSpace Plane) (he : ∀ z, e z = basePlane z)
    (ht : ∀ Q : Plane, Q.val ∈ BOrdinary → Q ∈ e.target)
    (φ : OpenPartialHomeomorph Plane SignModel) (S : Set Plane)
    (hc : IsPreconnected S) (hs : S ⊆ φ.source)
    (ho : ∀ z ∈ S, z.val ∈ BOrdinary) :
    IsPreconnected (e.symm '' S) ∧
    e.symm '' S ⊆ (e.trans φ).source ∧
    ∀ z ∈ e.symm '' S, z ∉ upperDrop := by
  have h : S ⊆ e.target := fun x hx => ht x (ho x hx)
  refine ⟨hc.image _ (e.continuousOn_symm.mono h), ?_, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨e.map_target (h hx), ?_⟩
    change e (e.symm x) ∈ φ.source
    rw [e.right_inv (h hx)]
    exact hs hx
  · rintro _ ⟨x,hx,rfl⟩ hd
    have hq : basePlane (e.symm x) ∈ lowerDrop := hd
    rw [← he, e.right_inv (h hx)] at hq
    exact bOrdinary_not_drop (ho x hx) hq.2

theorem seam_generator {x : Plane} (h : Crosses481 x) :
    ∃ (z : SheetSpace) (g : twisted25), basePlane z = x ∧ z ∉ upperDrop ∧
      g + g = 0 ∧ localTwisted z ≤ LinearMap.range (cyclicMap g).hom := by
  obtain ⟨y, φ, ψ, S, T, A, B, hS, hT, xs, xt, ys, yt, hs, ht, hso, hto,
    ha, hb, da, db⟩ := h
  obtain ⟨e, he, ho⟩ := positive_sheet x
  obtain ⟨cS, sS, oS⟩ := lift_piece e he ho φ S hS hs hso
  obtain ⟨cT, sT, oT⟩ := lift_piece e he ho ψ T hT ht hto
  have a := change_pullback e φ ψ x (ho x (hso x xs)) (hs xs) ha
  have b := change_pullback e φ ψ y (ho y (hso y ys)) (hs ys) hb
  have hx : e.symm x ∈ e.symm '' S := ⟨x,xs,rfl⟩
  obtain ⟨v, hv, hw⟩ := double_zero (X := SheetSpace) upperDrop upper_closed
    (e.trans φ) (e.trans ψ) _ _ cS cT (e.symm x) (e.symm y)
    hx ⟨x,xt,rfl⟩ ⟨y,ys,rfl⟩ ⟨y,yt,rfl⟩ sS sT oS oT A B a b da db
  refine ⟨e.symm x, toTwisted v, (he _).symm.trans (e.right_inv (ho _ (hso _ xs))),
    oS _ hx, ?_, ?_⟩
  · rw [← map_add, hv, map_zero]
  · rw [localTwisted, localImage, dite_eq_left (oS _ hx)]
    rintro _ ⟨u, rfl⟩
    obtain ⟨m, hm⟩ := hw u
    refine ⟨m, ?_⟩
    change m • toTwisted v = toTwisted (extendAt upperDrop 25 (e.symm x) (oS _ hx) u)
    rw [← map_zsmul, hm]

#print axioms lift_piece
#print axioms seam_generator
end
end MultiplicationBudget.DropUnion.Twisted481
