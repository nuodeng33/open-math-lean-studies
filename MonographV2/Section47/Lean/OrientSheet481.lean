import ActualCover481
import Seam481
import Ch4Geom.L007

/-! One fixed exterior coordinate orients the lifted B seam. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open Set Topology Filter
noncomputable section
set_option maxRecDepth 2100

theorem positive_sheet (x : Plane) :
    ∃ e : OpenPartialHomeomorph SheetSpace Plane,
      (∀ z, e z = basePlane z) ∧ (∀ Q : Plane, Q.val ∈ BOrdinary → Q ∈ e.target) := by
  obtain ⟨z, _⟩ := sheet_exists x
  have : Nonempty SheetSpace := ⟨z⟩
  let J := shapePiv8 .product20
  let V := {v : SheetSpace | 0 < v.val.2 J}
  have he : IsOpen V :=
    isOpen_lt continuous_const ((continuous_apply J).comp continuous_subtypeVal.snd)
  have hi : InjOn basePlane V := by
    intro a ha b hb h
    rcases sheet_fiber (z := b) (w := a) h with h'|h'
    · exact h'
    · subst a
      exact False.elim ((not_lt_of_ge (neg_nonpos.mpr (show 0 ≤ b.val.2 J from le_of_lt hb))) ha)
  let e := OpenPartialHomeomorph.ofContinuousOpen (hi.toPartialEquiv basePlane V)
    basePlane_continuous.continuousOn basePlane_isCoveringMap.isOpenMap he
  refine ⟨e, fun _ => rfl, ?_⟩
  intro Q hQ
  obtain ⟨u, hu⟩ := sheet_exists Q
  have hdet : blockDet Q.val J J ≠ 0 := hQ.2
  rw [← hu] at hdet
  change blockDet u.val.1.val J J ≠ 0 at hdet
  rw [sheet_minor] at hdet
  have hn : u.val.2 J ≠ 0 := left_ne_zero_of_mul hdet
  change Q ∈ basePlane '' V
  rcases lt_or_gt_of_ne hn with h|h
  · exact ⟨otherSheet u, neg_pos.mpr h, hu⟩
  · exact ⟨u, h, hu⟩

theorem change_pullback {U X E : Type} [TopologicalSpace U] [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : OpenPartialHomeomorph U X)
    (φ ψ : OpenPartialHomeomorph X E) (x : X) (he : x ∈ e.target) (hx : x ∈ φ.source)
    {A : E →L[ℝ] E} (ha : HasFDerivAt (ψ ∘ φ.symm) A (φ x)) :
    HasFDerivAt ((e.trans ψ) ∘ (e.trans φ).symm) A ((e.trans φ) (e.symm x)) := by
  change HasFDerivAt _ _ (φ (e (e.symm x)))
  rw [e.right_inv he]
  apply ha.congr_of_eventuallyEq
  have ht : φ.symm (φ x) ∈ e.target := by rw [φ.left_inv hx]; exact he
  filter_upwards [φ.symm.continuousAt (φ.map_source hx) (e.open_target.mem_nhds ht)] with y hy
  change ψ (e (e.symm (φ.symm y))) = ψ (φ.symm y)
  rw [e.right_inv hy]

#print axioms positive_sheet
#print axioms change_pullback
end
end MultiplicationBudget.DropUnion.Twisted481
