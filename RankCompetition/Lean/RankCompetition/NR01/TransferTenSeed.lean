module

public import RankCompetition.NR01.TransferTenAction
public import RankCompetition.NR01.TransferNineMoves

/-! Name the five-element active sets by their places in the
sorted support lists. At thirty vertices only the first
139 lists are required. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten.CapGeometry
open RankCompetition.NR01.Odd.Slice

abbrev Seat (p : Fin 276) := Fin (Nine.row p).length

def baseSet (p : Fin 276) (i : Seat p) : Finset (Fin 9) :=
  univ.filter fun j => ¬ (Nine.tile p.val i.val).testBit j.val

def cells (p : Fin 276) (S : Finset (Seat p)) : NineSets := S.image (baseSet p)

variable {W : Submodule ℝ V10} {b : V10} {a : Fin 10}

namespace Deletion

structure Roster (R : Deletion W b a) (p : Fin 276) where
  small : p.val < 139
  q : Equiv.Perm (Fin 9)
  e : Points R.U R.c ≃ Seat p
  read : ∀ y, baseSet p (e y) = (active y.val).image q

theorem roster (R : Deletion W b a) (hn : Fintype.card (Points R.U R.c) = 30) :
    ∃ p, Nonempty (Roster R p) := by
  obtain ⟨q,p,e,he,hf⟩ := Nine.generic_index R.gen R.ray R.dim (by omega)
  have hp : p.val < 139 := by
    rw [Nine.maskCount] at he
    split_ifs at he <;> omega
  refine ⟨p,⟨⟨hp,q,e,fun y => ?_⟩⟩⟩
  ext j
  obtain ⟨i,rfl⟩ := q.surjective j
  rw [baseSet,mem_filter,q.injective.mem_finset_image,Nine.tile_eq,hf,
    Nine.support_bit,mem_active]
  simp

namespace Roster
variable {R : Deletion W b a} {p : Fin 276} (D : Roster R p)

def removed : Finset (Seat p) := R.minus.image D.e

lemma below_eq : cells p D.removed = rename D.q R.below := by
  rw [cells,removed,below,rename,image_image,image_image]
  exact image_congr fun y _ => D.read y

lemma above_eq : cells p D.removedᶜ = rename D.q R.above := by
  have he : D.removedᶜ = R.minusᶜ.image D.e := by
    ext i
    obtain ⟨y,rfl⟩ := D.e.surjective i
    rw [mem_compl,removed,D.e.injective.mem_finset_image,
      D.e.injective.mem_finset_image,mem_compl]
  rw [he,cells,above,rename,image_image,image_image]
  exact image_congr fun y _ => D.read y

lemma removed_card : D.removed.card = R.below.card := by
  rw [removed,below,card_image_of_injective _ D.e.injective,
    card_image_of_injective _ (active_injective R.U R.c)]

end Roster
end Deletion

end RankCompetition.NR01.Odd.Ten.CapGeometry
