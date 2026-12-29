import UnitFrameCuts
import Mathlib.Data.Fin.VecNotation

namespace UnitChart

inductive Side | Z | X
  deriving DecidableEq

open Side

def vPlus : Side → ℤ × ℤ
  | Z => (1,0)
  | X => (1,1)

def vMinus : Side → ℤ × ℤ
  | Z => (0,1)
  | X => (1,-1)

def twist : Side → ℤ
  | Z => 1
  | X => -1

def det (x y : ℤ × ℤ) := x.1*y.2 - x.2*y.1

theorem crossBasis : ∀ s t, s ≠ t →
    det (vPlus s) (vMinus t)^2 = 1 := by intro s t; cases s <;> cases t <;> decide +kernel

theorem twoRoutes : ∀ s t, det (vPlus s) (vMinus t) -
    twist s * twist t * det (vPlus t) (vMinus s) = 0 := by intro s t; cases s <;> cases t <;> decide +kernel

theorem sameWay : ∀ s, twist s * twist s = 1 := by intro s; cases s <;> decide +kernel

theorem sixCut (a b c d e f : ℤ) (ac : a ≤ c) (ad' : a ≤ d)
    (bc : b ≤ c) (bd : b ≤ d) (ce : c ≤ e) (cf : c ≤ f)
    (de : d ≤ e) (df : d ≤ f)
    (h : ¬(a = b ∧ a = c ∧ a = d ∧ a = e ∧ a = f)) : a+b-e-f < 0 := by omega

theorem sixCost {R : Type} [CommRing R] (x y z : R) :
    (x+y)^2 + 4*(x^2+y^2)+2*z^2+(x-y)^2+z^2 =
      3*((x+y)^2+(x-y)^2+z^2) := by ring

end UnitChart
