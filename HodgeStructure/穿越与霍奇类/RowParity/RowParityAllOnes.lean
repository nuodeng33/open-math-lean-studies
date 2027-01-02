import RowParityToggle

namespace RowParity

open Finset
open scoped Classical

variable {κ : Type*} {F : Finset (Finset κ)} {s : Finset κ}

def MinimalBlocks (F : Finset (Finset κ)) :=
  ∀ a ∈ F, ∀ b ∈ F, a ⊆ b → a = b

theorem forced_row (h : MinimalBlocks F) (b : ↥F) {r : BlockRows F}
    (ha : Agrees (bits F) b.val r (fun _ => true)) :
    r = ⟨b,fun _ => true⟩ := by
  have hs : b.val ⊆ r.1.val := fun j hj => bits_on (ha j hj)
  have he : b = r.1 := Subtype.ext (h _ b.property _ r.1.property hs)
  obtain ⟨c,x⟩ := r
  change b = c at he
  subst c
  have hx : x = (fun _ => true) := by
    funext j
    exact (bits_in (r := ⟨b,x⟩) j.property).symm.trans (ha j.val j.property)
  rw [hx]

theorem forbidden (h : MinimalBlocks F) {b : Finset κ} (hb : b ∈ F) :
    ¬Paired (bits F) univ b := by
  let r : BlockRows F := ⟨⟨b,hb⟩,fun _ => true⟩
  rintro ⟨p,hp⟩
  obtain ⟨_,_,hne,he⟩ := hp r (mem_univ _)
  apply hne
  exact forced_row h ⟨b,hb⟩ (fun j hj => (he j hj).trans (bits_in (r := r) hj))

theorem family_iff (h : MinimalBlocks F) :
    Paired (bits F) univ s ↔ ∀ b ∈ F, ¬ b ⊆ s :=
  ⟨fun hp _ hb hs => forbidden h hb (paired_subset hp hs), missed_pairs⟩

end RowParity
