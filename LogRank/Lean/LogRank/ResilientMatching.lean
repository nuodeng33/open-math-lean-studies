module

public import LogRank.ResilientNarrow

/-! Maximal matchings of each color leave at most the short-side threshold unmatched on the shorter input list. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Resilient

open Finset Matrix LogRankConjecture Evasive
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable [Fintype X] [Fintype Y] {G : X → Y → Bool} {a : Bool}

def Matches (G : X → Y → Bool) (a : Bool) (S : Finset (X × Y)) : Prop :=
  (∀ z ∈ S, G z.1 z.2 = a) ∧ Set.InjOn Prod.fst (↑S : Set (X × Y)) ∧ Set.InjOn Prod.snd (↑S : Set (X × Y))

omit [Fintype X] [Fintype Y] in
theorem more {S : Finset (X × Y)} (h : Matches G a S)
    {x : X} {y : Y} (hx : x ∉ S.image Prod.fst) (hy : y ∉ S.image Prod.snd)
    (he : G x y = a) : Matches G a (insert (x,y) S) := by
  have hin {V : Type} (f : X × Y → V) (hf : f (x,y) ∉ S.image f)
      (hi : Set.InjOn f (↑S : Set (X × Y))) : Set.InjOn f (↑(insert (x,y) S) : Set (X × Y)) := by
    intro u hu v hv hm
    rcases mem_insert.mp hu with rfl|hu
    · rcases mem_insert.mp hv with rfl|hv
      · rfl
      exact (hf (mem_image.mpr ⟨v,hv,hm.symm⟩)).elim
    rcases mem_insert.mp hv with rfl|hv
    · exact (hf (mem_image.mpr ⟨u,hu,hm⟩)).elim
    exact hi hu hv hm
  refine ⟨fun z hz => ?_,hin Prod.fst hx h.2.1,hin Prod.snd hy h.2.2⟩
  rcases mem_insert.mp hz with rfl|hz
  · exact he
  exact h.1 z hz

theorem matching (hn : Narrow G k h) (hk : 0 < k) (a : Bool) :
    ∃ S, Matches G a S ∧ min (Fintype.card X) (Fintype.card Y) ≤ S.card+h := by
  let C := univ.filter (Matches G a)
  have hh : C.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [Matches]⟩⟩
  obtain ⟨S,hs,hc⟩ := C.exists_max_image Finset.card hh
  have hp := (mem_filter.mp hs).2
  refine ⟨S,hp,?_⟩
  by_contra! ht
  obtain ⟨x,hx,y,hy,he⟩ := hn.both_colors hk (S.image Prod.fst)ᶜ (S.image Prod.snd)ᶜ
    (by rw [card_compl,card_image_of_injOn hp.2.1];omega)
    (by rw [card_compl,card_image_of_injOn hp.2.2];omega) a
  have hu := mem_compl.mp hx
  have hv := mem_compl.mp hy
  have h₁ : (x,y) ∉ S := fun hz => hu (mem_image_of_mem Prod.fst hz)
  have h₂ := hc _ (mem_filter.mpr ⟨mem_univ _,more hp hu hv he⟩)
  rw [card_insert_of_notMem h₁] at h₂
  omega

end LogRank.Resilient
