import MotionCover
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Notation

noncomputable section
namespace PeriodMotion
open Matrix Finset
abbrev Point := Fin 10 → ZMod 2

def pairing (x y : Point) := ∑ i, x i*y i

def shade (a : ZMod 2) : ℚ := if a = 0 then 1 else -1

theorem addPairing (x y z : Point) : pairing x (y+z) = pairing x y + pairing x z := by
  simp only [pairing, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem pairingCom (x y : Point) : pairing x y = pairing y x := by
  simp only [pairing,mul_comm]

theorem shadeAdd (a b : ZMod 2) : shade (a+b) = shade a * shade b := by
  have h : ∀ c : ZMod 2, c=0 ∨ c=1 := by decide
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;>
    simp [shade,show (1:ZMod 2)+1=0 by decide]

theorem shadeFlip {a b : ZMod 2} (h : a+b=1) : shade a = -shade b := by
  revert a b
  decide

theorem shadeSquare (a : ZMod 2) : shade a * shade a = 1 := by
  simp only [shade]
  split <;> simp

theorem doublePoint (x : Point) : x+x = 0 := by
  funext i
  exact (show ∀ a : ZMod 2, a+a=0 by decide) (x i)

theorem shiftCancel (x z : Point) : x+z+z=x := by rw [add_assoc,doublePoint,add_zero]

theorem pointSize : Fintype.card Point = 1024 := by
  simp [Point, ZMod.card]

def signed (p z : Point) : Matrix Point Point ℚ :=
  Matrix.of fun x y => if y=x+z then shade (pairing p x) else 0

theorem signed_apply (p z x y : Point) :
    signed p z x y = if y=x+z then shade (pairing p x) else 0 := rfl

end PeriodMotion
