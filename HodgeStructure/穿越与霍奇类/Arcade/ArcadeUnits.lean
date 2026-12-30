import ArcadeGram
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.NormNum

namespace AbelSurface
open Matrix

variable {R : Type*} [Ring R] (e : ℕ → R) (read : R →+ ℤ)

theorem oriented_value (h : Law e) (o : read (top e) = 1) (d : ℤ) :
    read (pull e d d) = -d ∧
    read (pulledSix e false) - read (pulledSix e true) = 1 := by
  obtain ⟨a,b,c,_⟩ := test_both e h d
  rw [a,b,c,map_zero,map_zsmul,o]
  simp

theorem unit_five (d : ℤ) (hd : d ≠ 0) (x : ℚ)
    (h : 2 * x * det (gramFive d) = (-(d:ℚ))) : x = 1/4 := by
  rw [det_five,Int.cast_mul,Int.cast_neg,Int.cast_ofNat] at h
  have t : (d:ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
  apply mul_right_cancel₀ t
  calc
    x*d = (-1/4)*(2*x*(-2*d)) := by ring
    _ = _ := by rw [h];ring

theorem unit_six (x : ℚ) (h : 2*x*(((det gramSix : ℤ) : ℚ)-(-((det gramSix : ℤ) : ℚ))) = 1) :
    x = -1/4 := by
  rw [det_six,Int.cast_neg,Int.cast_one] at h
  calc
    x = (-1/4)*(2*x*(-1- -(-1))) := by ring
    _ = _ := by rw [h];ring

theorem two_units (h : Law e) (o : read (top e) = 1) (d : ℤ) (hd : d ≠ 0)
    (x y : ℚ)
    (A : 2*x*det (gramFive d) = read (pull e d d))
    (B : 2*y*(((det gramSix : ℤ) : ℚ)-(-((det gramSix : ℤ) : ℚ))) =
      ((read (pulledSix e false) - read (pulledSix e true) : ℤ) : ℚ)) :
    x = 1/4 ∧ y = -1/4 := by
  obtain ⟨g,k⟩ := oriented_value e read h o d
  rw [g,Int.cast_neg] at A
  rw [k,Int.cast_one] at B
  exact ⟨unit_five d hd x A,unit_six y B⟩

end AbelSurface
