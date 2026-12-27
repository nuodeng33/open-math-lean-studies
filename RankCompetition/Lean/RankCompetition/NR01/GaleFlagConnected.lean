module

public import RankCompetition.NR01.GaleFlagClosed

/-!
# An additional connected component would have an extremal ratio
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Filter Topology

namespace Diagram

namespace Loop

variable {α β : Type*} {D : Diagram α β} {L : ℕ} [NeZero L] (T : D.Loop L)
  {i j a b c d : Fin L} {x : α} {y : β}

variable [Fintype β]

theorem coverY (T : D.Loop L) (x : α) (y : β) (h : D.S x y = 0) : y ∈ Set.range T.Y := by
  by_contra hn
  let M := univ.filter (fun w => (∃ x, D.S x w = 0) ∧ w ∉ Set.range T.Y)
  have hm : y ∈ M := mem_filter.mpr ⟨mem_univ _,⟨x,h⟩,hn⟩
  let a := T.X 0
  let b := T.X (0+1)
  have hne : a ≠ b := T.injX.ne (T.step _)
  have hb : ∃ w, D.S b w = 0 := ⟨_,T.here _⟩
  have pos (w : β) (hw : w ∉ Set.range T.Y) : 0 < D.S b w :=
    (D.nn _ _).lt_of_ne (fun he => hw (T.row_mem (i := 0+1) he.symm))
  let ratio := fun w => D.S a w / D.S b w
  obtain ⟨z,hz,hmax⟩ := M.exists_max_image ratio ⟨y,hm⟩
  obtain ⟨⟨p,hp⟩,hz'⟩ := (mem_filter.mp hz).2
  obtain ⟨q,⟨hq,hqp⟩,_⟩ := D.col p z hp
  obtain ⟨l,⟨hl,hl'⟩,_⟩ := D.row p z hp
  obtain ⟨r,⟨hr,hr'⟩,_⟩ := D.row q z hq
  have bound (v : α) (hv : D.S v z = 0) (w : β) (hw : D.S v w = 0) :
      D.S a w * D.S b z ≤ D.S a z * D.S b w := by
    have hout := T.open_neighbor hv hz' hw
    have hmw : w ∈ M := mem_filter.mpr ⟨mem_univ _,⟨v,hw⟩,hout⟩
    exact (div_le_div_iff₀ (pos w hout) (pos z hz')).mp (hmax w hmw)
  have he := D.local_at hp hq hqp.symm hl hl' hr hr'
  exact (he.improves hne hb (pos z hz')).elim
    (fun e => e.not_ge (bound p hp l hl)) (fun e => e.not_ge (bound q hq r hr))

theorem coverX (T : D.Loop L) (x : α) (y : β) (h : D.S x y = 0) : x ∈ Set.range T.X := by
  obtain ⟨i,rfl⟩ := T.coverY x y h
  exact T.col_mem h

theorem length [Fintype α] (T : D.Loop L) :
    (univ.filter (fun x => ∃ y, D.S x y = 0)).card = L := by
  have he : univ.filter (fun x => ∃ y, D.S x y = 0) = univ.image T.X := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · rintro ⟨y,h⟩
      exact T.coverX x y h
    rintro ⟨i,rfl⟩
    exact ⟨_,T.here _⟩
  rw [he,card_image_of_injective _ T.injX,card_univ,Fintype.card_fin]


end Loop

end Diagram

end RankCompetition.NR01.Gale.Flag
