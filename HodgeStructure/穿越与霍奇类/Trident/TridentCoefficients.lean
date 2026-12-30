import TridentXi
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Algebra.Field.Rat

namespace Cross

def integ (x : ℚ) : Prop := ∃ a : ℤ, (a : ℚ) = x

structure Coef where
  a : ℚ
  b : ℚ
  c : ℚ
  e : ℚ

def tests (s d : ℤ) (w : Coef) :=
  integ w.a ∧ integ (s*w.b) ∧ integ (s*w.c) ∧ integ w.e ∧
  integ (w.b+w.c+d*w.e)

structure Integral where
  a : ℤ
  b : ℤ
  c : ℤ
  e : ℤ

def spans (s : ℤ) (w : Coef) (t : Integral) :=
  (t.a : ℚ) = w.a ∧ (t.b : ℚ) = s*w.b ∧ (t.c : ℚ) = w.b+w.c ∧
  (t.e : ℚ) = w.e

theorem recover (s d : ℤ) (w : Coef) (h : tests s d w) :
    ∃ t, spans s w t := by
  rcases h with ⟨⟨a,ha⟩,⟨b,hb⟩,_,⟨e,he⟩,⟨k,hk⟩⟩
  refine ⟨⟨a,b,k-d*e,e⟩,ha,hb,?_,he⟩
  dsimp
  rw [Int.cast_sub, Int.cast_mul,he,hk,add_sub_cancel_right]

theorem necessary (s d : ℤ) (w : Coef) {t : Integral} (h : spans s w t) :
    tests s d w := by
  obtain ⟨a,b,c,e⟩ := h
  refine ⟨⟨_,a⟩, ⟨_,b⟩, ⟨s*t.c-t.b,?_⟩, ⟨_,e⟩, ⟨t.c+d*t.e,?_⟩⟩
  · rw [Int.cast_sub,Int.cast_mul,c,b]
    ring
  · rw [Int.cast_add,Int.cast_mul,c,e]

theorem five_iff (s d : ℤ) (w : Coef) :
    tests s d w ↔ ∃ t, spans s w t :=
  ⟨recover s d w,fun ⟨_,h⟩ => necessary s d w h⟩

end Cross
