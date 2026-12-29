import KummerWall
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp

namespace CurveLift

section
variable {I J L : Type*} [DecidableEq I] [DecidableEq J] [Fintype L]
variable {R : Type*} [Ring R]

def delta (i j : I) : R := if i = j then 1 else 0

/-- A Kronecker sum has zero entries between distinct labels on both sides.
The sum on the left retains *all* intermediate indices. -/
theorem crossed (u : L → I → J → R) (v : I → J → L → R)
    (a : I → I → R) (b : J → J → R)
    (h : ∀ i j k t, ∑ l, v i j l * u l k t =
        a i k * delta j t + delta i k * b j t)
    {i k : I} {j t : J} (h₁ : i ≠ k) (h₂ : j ≠ t) :
    ∑ l, v i j l * u l k t = 0 := by
  rw [h]
  simp [delta,h₁,h₂]

end

structure Slice where
  lower : ℕ
  upper : ℕ
  core : Prop
  boundL : lower ≤ 18
  boundU : upper ≤ 18
  wholeL : core → lower = 18
  wholeC : upper ≠ 0 → core
  nonempty : lower ≠ 0 ∨ core ∨ upper ≠ 0
  proper : ¬(lower = 18 ∧ core ∧ upper = 18)

theorem fewerUpper (w : Slice) : w.upper < w.lower := by
  have h := w.boundU
  by_cases hx : w.core
  · have hl := w.wholeL hx
    have hu : w.upper ≠ 18 := fun he => w.proper ⟨hl,hx,he⟩
    omega
  · have hu : w.upper = 0 := by
      by_contra hne
      exact hx (w.wholeC hne)
    have hn : w.lower ≠ 0 := w.nonempty.resolve_right (by simp [hx,hu])
    omega

def gap (t : ℚ) := t/(1-t^2) + 8*t/(1-t^2)

theorem slopeSplit (t : ℚ) (ht : 0 < t) (ht' : t < 1) :
    gap t = 9*t/(1-t^2) ∧ 0 < gap t := by
  have hz : 0 < 1-t^2 := by nlinarith
  have h : gap t = 9*t/(1-t^2) := by unfold gap; ring
  refine ⟨h,?_⟩
  rw [h]
  exact div_pos (by linarith) hz

theorem inside (w : Slice) (t e : ℚ) (ht : 0 < t) (ht' : t < 1) (he : 0 ≤ e) :
    24*(w.upper : ℚ)*gap t - 24*(w.lower : ℚ)*gap t - e < 0 := by
  have h : (w.upper : ℚ) < w.lower := by exact_mod_cast fewerUpper w
  have h' := (slopeSplit t ht ht').2
  linarith only [mul_lt_mul_of_pos_right h h', he]

/-- Strictly negative slopes separated by a uniform gap on the wall. -/
theorem strictPart (c x y z : ℚ) (hx : x ≤ -c)
    (hy : 0 < y) (hz : z < y*c) : y*x + z < 0 := by
  linarith only [mul_le_mul_of_nonneg_left hx hy.le, hz]

end CurveLift
