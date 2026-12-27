import Mathlib.Topology.Covering.Basic

/-! A compact two-sheet projection with a continuous free sheet exchange
is a covering map. This criterion does not assume local trivializations. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open Topology Set Function

theorem covering_of_free_swap {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [T2Space E] [T2Space X] [CompactSpace E]
    (p : E → X) (hp : Continuous p) (hs : Surjective p)
    (s : E → E) (hc : Continuous s)
    (hn : ∀ x, s x ≠ x) (he : ∀ x, p (s x) = p x)
    (hf : ∀ x y, p x = p y → x = y ∨ x = s y) : IsCoveringMap p := by
  have ho : IsOpenMap p := by
    intro W hW
    have hpre : p ⁻¹' (p '' W) = W ∪ s ⁻¹' W := by
      ext x
      constructor
      · rintro ⟨y, hy, eq⟩
        rcases hf y x eq with rfl | rfl
        · exact Or.inl hy
        · exact Or.inr hy
      · rintro (h | h)
        · exact ⟨x, h, rfl⟩
        · exact ⟨s x, h, he x⟩
    have hq := hp.isClosedMap.isQuotientMap hp hs
    apply hq.isOpen_preimage.mp
    rw [hpre]
    exact hW.union (hW.preimage hc)
  apply isLocalHomeomorph_iff_isCoveringMap.mp
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr ?_
  intro x
  obtain ⟨U, V, hU, hV, hx, hsx, hd⟩ := t2_separation (Ne.symm (hn x))
  let W := U ∩ s ⁻¹' V
  have hW : IsOpen W := hU.inter (hV.preimage hc)
  refine ⟨W, hW.mem_nhds ⟨hx, hsx⟩, isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨hp.comp continuous_subtypeVal, ?_, ho.domRestrict hW⟩⟩
  intro a b hab
  rcases hf a.val b.val hab with eq|eq
  · exact Subtype.ext eq
  · have ha : a.val ∈ U := a.property.1
    have hb : s b.val ∈ V := b.property.2
    rw [eq] at ha
    exact False.elim (Set.disjoint_left.mp hd ha hb)

#print axioms covering_of_free_swap
end MultiplicationBudget.DropUnion.Twisted481
