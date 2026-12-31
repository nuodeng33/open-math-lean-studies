import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace QuarticContact

def hess (x : ℤ) := (((5*x-40)*x+105)*x-100)*x+24

def prim (x : ℤ) := ((((2*x-24)*x+105)*x-200)*x+144)*x*x

def b (y : ℤ) := (y-5)*(y-6)*(y-7)

def conic (x y : ℤ) : ℤ := 170 - 69*y+7*y*y+26*x-6*x*y+2*x*x

def val (i : ℕ) (x y : ℤ) : ℤ :=
  match i with
  | 0 => b y
  | 1 => y^4-217*y*y+1716*y-3780
  | 2 => x*b y
  | 3 => 504-156*y+12*y*y+x*(-588+175*y-13*y*y)
       +x*x*(161-44*y+3*y*y)+x*x*x*(y-7)
  | _ => -504+156*y-12*y*y+x*(894-291*y+23*y*y)
       +x*x*(-238+87*y-7*y*y)-14*x*x*x+2*x^4

def dx (i : ℕ) (x y : ℤ) : ℤ :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => b y
  | 3 => (-588+175*y-13*y*y)+2*x*(161-44*y+3*y*y)+3*x*x*(y-7)
  | _ => (894-291*y+23*y*y)+2*x*(-238+87*y-7*y*y)-42*x*x+8*x^3

def dy (i : ℕ) (x y : ℤ) : ℤ :=
  match i with
  | 0 => 3*y*y-36*y+107
  | 1 => 4*y^3-434*y+1716
  | 2 => x*(3*y*y-36*y+107)
  | 3 => -156+24*y+x*(175-26*y)+x*x*(-44+6*y)+x^3
  | _ => 156-24*y+x*(-291+46*y)+x*x*(87-14*y)

def denominator (r : Bool) (x y : ℤ) : ℤ :=
  b y * hess x * hess y * (if r then hess x else hess y)

def weight (r : Bool) (x y : ℤ) : ℤ :=
  (2903040 / denominator r x y) * conic x y * (prim x + prim y + 204)

def sum5 (f : ℤ → ℤ) : ℤ := f 0 + f 1 + f 2 + f 3 + f 4

def entry (r : Bool) (i j : ℕ) : ℤ :=
  let d := if r then dx else dy
  sum5 fun x => sum5 fun y =>
    weight r x y * (val i x y * d j x y - val j x y * d i x y)

set_option maxHeartbeats 1000000 in
theorem grid (x y : Fin 5) (r : Bool) :
    weight r x.val y.val * denominator r x.val y.val =
      2903040 * conic x.val y.val * (prim x.val + prim y.val + 204) ∧
    denominator r x.val y.val ≠ 0 := by
  fin_cases x <;> fin_cases y <;> cases r <;> decide +kernel

theorem grid01 : entry true 0 1 = 0 ∧ entry false 0 1 = 14901667200 := by
  decide +kernel

theorem grid02 : entry true 0 2 = 12806640000 ∧ entry false 0 2 = 0 := by
  decide +kernel

theorem grid03 : entry true 0 3 = 1623888000 ∧ entry false 0 3 = -5377428000 := by
  decide +kernel

theorem grid04 : entry true 0 4 = 24831273600 ∧ entry false 0 4 = 16286356800 := by
  decide +kernel

theorem grid12 : entry true 1 2 = 315069592320 ∧ entry false 1 2 = -35002679040 := by
  decide +kernel

theorem grid13 : entry true 1 3 = 37029000960 ∧ entry false 1 3 = -94843042560 := by
  decide +kernel

theorem grid14 : entry true 1 4 = 510508776960 ∧ entry false 1 4 = 294273302400 := by
  decide +kernel

theorem grid23 : entry true 2 3 = -15008716800 ∧ entry false 2 3 = -4382048160 := by
  decide +kernel

theorem grid24 : entry true 2 4 = 98614333440 ∧ entry false 2 4 = -11810473920 := by
  decide +kernel

theorem grid34 : entry true 3 4 = 26505239040 ∧ entry false 3 4 = 0 := by
  decide +kernel

def yOf : ℕ → ℤ
  | 0 | 2 => 5
  | 1 | 4 => 6
  | _ => 7

theorem s_zeros (x : Fin 5) : conic x.val (yOf x.val) = 0 := by
  fin_cases x <;> decide +kernel

set_option maxHeartbeats 1000000 in
theorem t_zeros (i x : Fin 5) (y : Fin 3) :
    yOf x.val ≠ (y.val : ℤ) + 5 → val i.val x.val (y.val + 5) = 0 := by
  fin_cases i <;> fin_cases x <;> fin_cases y <;> decide +kernel

end QuarticContact
