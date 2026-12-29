module

public import LogRank.NestedWeight

/-! One unit per singleton and a simultaneous bound on all paired zero positions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Nested

open Finset Matrix LogRankConjecture
open scoped Classical
open Tally
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {N a p u g s : ℕ}

variable [Fintype Z] {P : Source Z p a} {w : Fin (2^a) → Z}

theorem Good.zeros (h : Good P w) (hr : p ≤ r) (e : Fin m ↪ Fin (2^a)) :
    Bounded (sample P hr (w ∘ e)) false m (limit p a) := by
  refine ⟨Sum.inr,Sum.inr,fun i => (old P hr _ _).trans (P.rare.diag _),?_⟩
  intro A B hv
  let S := univ.filter (fun i : Fin m =>
    (Sum.inr i : Fin r ⊕ Fin m) ∈ A ∧ (Sum.inr i : Fin r ⊕ Fin m) ∈ B)
  change S.card ≤ _
  rw [← card_image_of_injective S e.injective]
  apply h.narrow
  intro i hi j hj
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  exact (old P hr _ _).symm.trans (hv _ (mem_filter.mp hx).2.1 _ (mem_filter.mp hy).2.2)

theorem ones (P : Source Z p a) (hr : p ≤ r) (v : Fin m → Z) :
    Bounded (sample P hr v) true r 1 := by
  refine ⟨Sum.inl,Sum.inl,fun i => (singles P hr i i).trans (decide_eq_true rfl),?_⟩
  intro A B hv
  apply card_le_one.mpr
  intro i hi j hj
  apply of_decide_eq_true
  exact (singles P hr i j).symm.trans (hv _ (mem_filter.mp hi).2.1 _ (mem_filter.mp hj).2.2)

theorem Good.exact_rank (h : Good P w) (hr : p ≤ r) (e : Fin m ↪ Fin (2^a)) :
    (commMatrix (sample P hr (w ∘ e))).rank = r ∧
      Function.Injective (sample P hr (w ∘ e)) ∧
      Function.Injective (Function.swap (sample P hr (w ∘ e))) := by
  refine ⟨le_antisymm (width_rank (unambiguous P hr _).width)
    (diag_rank (u := Sum.inl) (v := Sum.inl) ?_),h.distinct_inputs hr e⟩
  exact singles P hr

end LogRank.Nested
