import ParityB5Asymptotic

/-! Finite word lists persist upper semicontinuously under common
small changes of both the initial coordinate and the model. The
joint closed-graph condition is essential: just having a finite
alphabet does not allow perturbations that violate the limiting
weak guards or close a previously nonzero denominator. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Filter Finset
open scoped Topology Classical
variable {W Q X : Type} [Fintype W] [TopologicalSpace Q] [TopologicalSpace X]

theorem stable_word_subset (S : W → Set (Q × X)) (hS : ∀ w, IsClosed (S w))
    (q : Q) (x : X) :
    ∃ U ∈ 𝓝 q, ∃ V ∈ 𝓝 x, ∀ w : W,
      (∃ p ∈ U, ∃ y ∈ V, (p,y) ∈ S w) → (q,x) ∈ S w := by
  have h (w : W) : ∀ᶠ p : Q × X in 𝓝 (q,x), p ∈ S w → (q,x) ∈ S w := by
    by_cases hp : (q,x) ∈ S w
    · exact Eventually.of_forall fun _ _ => hp
    · filter_upwards [(hS w).isOpen_compl.mem_nhds hp] with p ht hh
      exact (ht hh).elim
  have hh := eventually_all.mpr h
  rw [nhds_prod_eq] at hh
  obtain ⟨U,hU,V,hV,hmem⟩ := mem_prod_iff.mp hh
  refine ⟨U,hU,V,hV,fun w h => ?_⟩
  obtain ⟨p,hp,y,hy,hpy⟩ := h
  exact (hmem (show (p,y) ∈ U ×ˢ V from ⟨hp,hy⟩)) w hpy

theorem stable_word_count (S : W → Set (Q × X)) (hS : ∀ w, IsClosed (S w))
    (q : Q) (x : X) :
    ∃ U ∈ 𝓝 q, ∃ V ∈ 𝓝 x,
      (univ.filter fun w => ∃ p ∈ U, ∃ y ∈ V, (p,y) ∈ S w).card ≤
      (univ.filter fun w => (q,x) ∈ S w).card := by
  obtain ⟨U,hU,V,hV,h⟩ := stable_word_subset S hS q x
  refine ⟨U,hU,V,hV,Finset.card_le_card ?_⟩
  intro w hw
  exact mem_filter.mpr ⟨mem_univ _,h _ (mem_filter.mp hw).2⟩

#print axioms stable_word_count
end MAIS.CoinLine.Parity.History
