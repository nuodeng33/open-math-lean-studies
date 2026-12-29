module

public import LogRank.RelayTiles

/-! For most positions of the second word the chosen tile projects onto almost all pairs at that position. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Relay

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {M : A → B → Bool} {l : Left m t q Y → A} {v : V → Y}
  {H : B → Fin m → Finset (Fin t)}
variable [Fintype V]

def assign (l : Left m t q Y → A) (v : V → Y) (j : Fin m) (p : Picks t q V) :=
  l (j,relabel v p)

def sectionAt (D : Tiles M b) (l : Left m t q Y → A) (v : V → Y) (j : Fin m) (a : Tag b) :=
  univ.filter fun p => assign l v j p ∈ D.rows a

structure Tags (D : Tiles M b) (l : Left m t q Y → A) (v : V → Y) where
  chosen : Fin m → B → Tag b
  valid : ∀ j z, z ∈ D.columns (chosen j z)
  size : ∀ j z, Fintype.card (Picks t q V) ≤ 2^(b+1)*(sectionAt D l v j (chosen j z)).card

theorem tagging [Nonempty V] (D : Tiles M b) (l : Left m t q Y → A) (v : V → Y)
    (hq : 0 < q) : Nonempty (Tags D l v) := by
  let : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
  choose a ha hs using fun j z => D.pick (assign l v j) z
  exact ⟨⟨a,ha,hs⟩⟩

variable {D : Tiles M b}

def reject (G : Tags D l v) (z : B) (j : Fin m) :=
  small (sectionAt D l v j (G.chosen j z)) 64

theorem reject_budget [Nonempty V] (G : Tags D l v) (hq : 0 < q)
    (ht : 4194304*(b+1) ≤ t) (z : B) (j : Fin m) :
    65536*(reject G z j).card ≤ t := by
  let : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
  have hh : (reject G z j).card ≤ 64*(b+1) :=
    few (G.size j z) (by decide) (by norm_num)
  omega

theorem permits (G : Tags D l v) (z : B) (j : Fin m) (i : Fin t)
    (hi : i ∉ reject G z j) :
    63*Fintype.card (Fin q × V) ≤ 64*(proj (sectionAt D l v j (G.chosen j z)) i).card :=
  le_of_not_gt (fun hn => hi (mem_filter.mpr ⟨mem_univ _,hn⟩))

end LogRank.Relay
