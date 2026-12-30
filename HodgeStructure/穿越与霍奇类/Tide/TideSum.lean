import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace ShortLevel
open Finset
noncomputable section
variable {n : ℕ} [NeZero n]

abbrev Vec (m : ℕ) := ZMod m → ℚ
def shift (s : ZMod n) (x : Vec n) : Vec n := fun j => x (j+s)
def wave (x : Vec n) := shift 2 x-shift (-2) x
def lap (x : Vec n) := shift 1 x + shift (-1) x - (2:ℚ) • x
def weight (p : ℚ) (x : Vec n) := p • (p • x + wave x)
def pressure (p a : ℚ) (x : Vec n) := lap x + a • weight p x
def size (x : Vec n) := ∑ j, |x j|

theorem size_pos (x : Vec n) : 0 ≤ size x := sum_nonneg fun _ _ => abs_nonneg _

theorem size_turn (s : ZMod n) (x : Vec n) : size (shift s x) = size x := by
  exact Equiv.sum_comp (Equiv.addRight s) (fun j => |x j|)

theorem size_scale (q : ℚ) (x : Vec n) : size (q • x) = |q| * size x := by
  simp only [size,Pi.smul_apply,smul_eq_mul,abs_mul,mul_sum]

theorem size_add (x y : Vec n) : size (x+y) ≤ size x + size y := by
  unfold size
  rw [←sum_add_distrib]
  exact sum_le_sum fun j _ => abs_add_le _ _

theorem size_sub (x y : Vec n) : size (x-y) ≤ size x + size y := by
  unfold size
  rw [←sum_add_distrib]
  exact sum_le_sum fun j _ => abs_sub _ _

theorem size_wave (x : Vec n) : size (wave x) ≤ 2*size x := by
  have h := size_sub (shift 2 x) (shift (-2) x)
  rw [size_turn,size_turn,←two_mul] at h
  exact h

theorem size_lap (x : Vec n) : size (lap x) ≤ 4*size x := by
  have h := size_sub (shift 1 x + shift (-1) x) ((2:ℚ) • x)
  have g := size_add (shift 1 x) (shift (-1) x)
  rw [size_turn,size_turn] at g
  rw [size_scale,abs_of_pos (show (0:ℚ)<2 by decide)] at h
  unfold lap
  linarith

end
end ShortLevel
