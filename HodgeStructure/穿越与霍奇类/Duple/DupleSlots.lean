import DupleSurface
import Mathlib.Data.Fin.Basic

namespace Duple

def curve (j : ℕ) := 3 - (3*(j%5) + (2*j)%5)/5
def fixed (j : ℕ) : ℤ := if 0 < j%5 ∧ j%5 ≤ 2 then 1 else -1

theorem holomorphic : (curve 1,curve 2,curve 3,curve 4) = (2,1,1,0) := by decide

theorem mixed (i j : Fin 5) : ((j.val+3*i.val)%5=0 ↔ j.val=(2*i.val)%5) := by
  omega

theorem crossing (i : Fin 5) :
    (i.val + (2*((2*i.val)%5))%5)%5=0 := by
  omega

def value (k : ℕ) : ℤ :=
  fixed (k*3) - if k=2 then 2 else 0

theorem convert : value 1 = -1 ∧ value 2 = -1 ∧ fixed 4 = -1 ∧ fixed 8 = -1 := by decide

theorem defect : 3*(4-1)+(4-2) = (11:ℕ) ∧ 11 > 4*4-2*5 := by decide

def out (j k : ℕ) (upper : Bool) : ℤ :=
  fixed (j*k) + if upper then
    (if curve (2*j*k)=0 then -1 else 1) else
    (if curve (2*j*k)=2 then 1 else -1)

theorem align (s : Bool) :
    out 1 1 s = (if s then 2 else 0) ∧ out 1 2 s=0 ∧
    out 3 2 s = (if s then 2 else 0) ∧ out 3 1 s=0 := by
  cases s <;> decide

theorem together (s t : Bool) :
    out 1 1 s + out 3 1 t + value 1 = (if s then 1 else -1) ∧
    out 1 2 s + out 3 2 t + value 2 = (if t then 1 else -1) := by
  have a := align s
  have b := align t
  obtain ⟨y,z,_⟩ := convert
  rw [a.1,a.2.1,b.2.2.1,b.2.2.2,y,z]
  cases s <;> cases t <;> decide

end Duple
