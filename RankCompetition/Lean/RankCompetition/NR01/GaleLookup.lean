module

public import RankCompetition.NR01.GaleRules

/-!
Index each face by the same key used in the minimum condition. No uniqueness of the entries of a roster is assumed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale

/-- Use one index for each face, chosen independently of its position. -/
def findFace (z : Roster) (F : Face) : ℕ :=
  if h : ∃ j < z.size, F = unpack (z.entry j) then h.choose else 0

def index (z : Roster) (f : Fin 25 → Face) (i : ℕ) : ℕ :=
  if h : i < 25 then findFace z (f ⟨i,h⟩) else 0

variable {z : Roster} {f : Fin 25 → Face} {q i j k m : ℕ}

namespace Pattern

variable (h : Pattern z f)
include h

theorem at_index (hi : i < 25) :
    index z f i < z.size ∧ f ⟨i,hi⟩ = unpack (z.entry (index z f i)) := by
  have hx := h.eligible ⟨i,hi⟩
  rw [index,dite_eq_left hi,findFace,dite_eq_left hx]
  exact hx.choose_spec

theorem index_inj : Set.InjOn (index z f) (range 25 : Finset ℕ) := by
  intro i hi j hj he
  have hi' := h.at_index (mem_range.mp hi)
  have hj' := h.at_index (mem_range.mp hj)
  rw [he] at hi'
  exact congrArg Fin.val (h.inj (hi'.2.trans hj'.2.symm))

theorem edge_eq (hi : i < 24) :
    joint z (index z f i) (index z f (i+1)) = change f ⟨i,hi⟩ := by
  rw [joint, ← (h.at_index (show i < 25 by omega)).2,
    ← (h.at_index (show i+1 < 25 by omega)).2]
  rfl

theorem singleton_below (hk : k < 25) (hk' : 0 < k) :
    joint z (index z f k) (index z f k) ⊆ change f ⟨k-1,by omega⟩ := by
  rw [joint,union_self,← (h.at_index hk).2]
  have he : (⟨k-1,by omega⟩ : Fin 24).succ = ⟨k,hk⟩ :=
    Fin.ext (Nat.sub_add_cancel hk')
  rw [change,he]
  exact subset_union_right

theorem old_edge (hv : valid z q) (hi : i+1 < k) (hk : k < 25) :
    ¬(edge (tape z q) (index z f) i).contained.testBit (index z f k) := by
  intro ht
  have he := last_tape hv (h.at_index hk).1 ht
  rw [h.edge_eq (by omega),← (h.at_index hk).2] at he
  exact h.future _ _ hi he

theorem cut_order (hv : valid z q) (hm : m < 127) :
    Avoids f (unpack (column q m)) (unpack (column q (128+m))) := by
  rcases valid_cut hv hm with he|he
  · exact (h.separation _ _ he).1
  exact (h.separation _ _ he).2

end Pattern

end RankCompetition.NR01.Gale
