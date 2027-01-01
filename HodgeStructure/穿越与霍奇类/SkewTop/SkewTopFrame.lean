import SkewTopDeg

namespace SkewTop

open Module
variable {V : Type*} [AddCommGroup V] [Module ℚ V] {B : Form V}
variable {n : ℕ}

def Standard (B : Form V) (w : Fin n → Bool → V) : Prop :=
  ∀ i j b c, B (w i b) (w j c) = if i = j then entry b c else 0

def extend (B : Form V) (x y : V) (w : Fin n → Bool → rest B x y) :
    Fin (n+1) → Bool → V :=
  Fin.cons (cell x y) (fun i b => (w i b).val)

theorem at_first (x y : V) (w : Fin n → Bool → rest B x y) (b) :
    extend B x y w 0 b = cell x y b := by simp [extend]

theorem after (x y : V) (w : Fin n → Bool → rest B x y) (i : Fin n) (b) :
    extend B x y w i.succ b = (w i b).val := by simp [extend]

theorem no_cross (x y : V) (b) (z : rest B x y) : B (cell x y b) z = 0 := by
  obtain ⟨hx,hy⟩ := vanish z
  cases b <;> simp [cell, hx, hy]

end SkewTop
