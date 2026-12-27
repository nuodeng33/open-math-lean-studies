module

public import RankCompetition.NR01.GaleFlagTimeline

/-!
Changing the cut and orientation of the cycle preserves the strict two by two inequalities.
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

def rotate (o : Fin L) : Cycle V W u v b c L where
  X i := C.X (o+i)
  Y i := C.Y (o+i)
  injX := C.injX.comp (add_right_injective o)
  injY := C.injY.comp (add_right_injective o)
  coverX x y h := by
    obtain ⟨i,rfl⟩ := C.coverX x y h
    exact ⟨i-o,by rw [add_sub_cancel]⟩
  coverY x y h := by
    obtain ⟨i,rfl⟩ := C.coverY x y h
    exact ⟨i-o,by rw [add_sub_cancel]⟩
  touch i j := by rw [C.touch,add_assoc,add_right_inj,add_right_inj]
  strict i j k l hij hjk hkl :=
    C.strict _ _ _ _ (by rwa [add_sub_add_left_eq_sub])
      (by rwa [add_sub_add_left_eq_sub,add_sub_add_left_eq_sub])
      (by rwa [add_sub_add_left_eq_sub,add_sub_add_left_eq_sub])

theorem backwards_gap {i j k : Fin L}
    (h : 0 < (j-i).val) (e : (j-i).val ≤ (k-i).val) :
    (1-k-(1+1-j)).val = L - 1 - (k-i).val + (j-i).val := by
  have hl : 1 < L := by omega
  have hh := Diagram.Loop.back_dist (a:=i) (c:=j) hl h
  rw [show 1-k-(1+1-j) = (j-1-i)-(k-i) by abel,delta]
  split_ifs <;> omega

def reverse : Cycle V W u v b c L where
  X i := C.X (1+1-i)
  Y i := C.Y (1-i)
  injX := fun _ _ e => sub_right_inj.mp (C.injX e)
  injY := fun _ _ e => sub_right_inj.mp (C.injY e)
  coverX x y h := by
    obtain ⟨i,rfl⟩ := C.coverX x y h
    exact ⟨1+1-i,by rw [sub_sub_cancel]⟩
  coverY x y h := by
    obtain ⟨i,rfl⟩ := C.coverY x y h
    exact ⟨1-i,by rw [sub_sub_cancel]⟩
  touch i j := by
    rw [C.touch,show 1-j+1=1+1-j by abel,← show 1+1-(j+1)=1-j by abel,
      sub_right_inj,sub_right_inj,or_comm]
  strict i j k l hij hjk hkl := by
    have h := C.strict (1+1-j) (1+1-i) (1-l) (1-k)
      (by rwa [show 1+1-i-(1+1-j)=j-i by abel])
      (by rw [show 1+1-i-(1+1-j)=j-i by abel,backwards_gap hij (hjk.trans hkl.le)]
          omega)
      (by rw [backwards_gap hij (hjk.trans hkl.le),backwards_gap hij hjk]
          omega)
    rw [mul_comm,mul_comm (weight (C.X (1+1-i)).val (C.Y (1-k)).val)]
    exact h

end Cycle

end RankCompetition.NR01.Gale.Flag
