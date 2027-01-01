import QuadricSplitPlane
import Mathlib.Data.List.Induction

namespace QuadricSplit

variable {R : Type*} [Ring R]

def Normal (z : R) (L : List R) := ∀ w ∈ L, Anti z w

def Frame : List R → Prop
  | [] => True
  | [_] => False
  | x::y::L => Plane x y ∧ Normal x L ∧ Normal y L ∧ Frame L

def volume (ι : R) : List R → R
  | [] => 1
  | [x] => x
  | x::y::L => (ι*(x*y))*volume ι L

variable {ι x y z : R}

theorem first_square {L : List R} (f : Frame L) (m : z ∈ L) : z*z = 1 := by
  induction L using List.twoStepInduction with
  | nil => contradiction
  | singleton _ => exact False.elim f
  | cons_cons x y l ih _ =>
    rw [Frame] at f
    simp only [List.mem_cons] at m
    rcases m with rfl|rfl|h
    · exact f.1.1
    · exact f.1.2.1
    · exact ih f.2.2.2 h

theorem normal_volume {L : List R} (hi : ScalarI ι) (f : Frame L) (h : Normal z L) :
    Commute z (volume ι L) := by
  induction L using List.twoStepInduction with
  | nil => exact Commute.one_right _
  | singleton _ => exact False.elim f
  | cons_cons x y l ih _ =>
    rw [Frame] at f
    rw [volume]
    exact (plane_commute hi (h x (by simp)) (h y (by simp))).mul_right
      (ih f.2.2.2 (fun w hw => h w (by simp [hw])))

theorem volume_square {L : List R} (hi : ScalarI ι) (f : Frame L) :
    volume ι L * volume ι L = 1 := by
  induction L using List.twoStepInduction with
  | nil => exact one_mul _
  | singleton _ => exact False.elim f
  | cons_cons x y l ih _ =>
    rw [Frame] at f
    rw [volume]
    generalize hd : ι * (x*y) = w
    have hw : w*w=1 := hd ▸ plane_square hi f.1
    have cm : Commute (volume ι l) w := by
      rw [←hd]
      exact (hi.central _).symm.mul_right
        ((normal_volume hi f.2.2.2 f.2.1).symm.mul_right
          (normal_volume hi f.2.2.2 f.2.2.1).symm)
    rw [←mul_assoc,mul_assoc w (volume ι l) w,cm.eq,←mul_assoc w w,hw,one_mul,
        ih f.2.2.2]

end QuadricSplit
