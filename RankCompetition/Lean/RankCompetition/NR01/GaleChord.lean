module

public import RankCompetition.NR01.GaleStripe
public import RankCompetition.NR01.GaleMin

/-!
Strict signs of the chords on either side of a cut in the alternating cycle.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Odd.Slice Filter Topology

variable {V W : Submodule ℝ E} {x y u v c b z : E}

namespace Cycle

variable {L : ℕ} [NeZero L] (C : Cycle V W u v b c L)

def chord (i k : Fin L) : E :=
  weight (C.X i).val (C.Y k).val • (C.X (i+1)).val -
    weight (C.X (i+1)).val (C.Y k).val • (C.X i).val

theorem chord_mem (ha : Anchor V u b) (i k : Fin L) : C.chord i k ∈ V :=
  V.sub_mem (V.smul_mem _ ((ha.feasible _).mp (C.X (i+1)).property.1).1)
    (V.smul_mem _ ((ha.feasible _).mp (C.X i).property.1).1)

theorem chord_eval (i k j : Fin L) :
    weight (C.chord i k) (C.Y j).val =
    weight (C.X i).val (C.Y k).val * weight (C.X (i+1)).val (C.Y j).val -
    weight (C.X (i+1)).val (C.Y k).val * weight (C.X i).val (C.Y j).val := by
  rw [symmetry,chord,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    symmetry (C.Y j).val,symmetry (C.Y j).val]

theorem chord_left (i k : Fin L) : weight (C.chord i k) (C.Y i).val = 0 := by
  rw [chord_eval,(C.zeros (i+1) i).mpr (.inr rfl),(C.zeros i i).mpr (.inl rfl),
    mul_zero,mul_zero,sub_zero]

theorem chord_right (i k : Fin L) : weight (C.chord i k) (C.Y k).val = 0 := by
  rw [chord_eval,mul_comm,sub_self]

theorem chord_side {i j k : Fin L} (hj : 0 < (j-i).val) (hk : (j-i).val < (k-i).val) :
    weight (C.chord i k) (C.Y j).val < 0 ∧ 0 < weight (C.chord i j) (C.Y k).val := by
  have he : (i+1-i).val = 1 := by
    rw [add_sub_cancel_left,Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  have ht := C.strict i (i+1) j k (by omega) (by omega) hk
  rw [chord_eval,chord_eval,sub_neg,sub_pos,mul_comm (weight (C.X (i+1)).val (C.Y k).val),
    mul_comm (weight (C.X (i+1)).val (C.Y j).val)]
  exact ⟨ht,ht⟩

theorem y_pos (ha : Anchor V u b) (hb : Anchor W v c) (i : Fin L) :
    0 < weight b (C.Y i).val := by
  have h := (hb.feasible _).mp (C.Y i).property.1
  refine dot_pos ha.2.1 h.2.1 ?_
  intro he
  have hh := h.2.2
  rw [he,map_zero] at hh
  exact zero_ne_one hh

end Cycle

end RankCompetition.NR01.Gale.Flag
