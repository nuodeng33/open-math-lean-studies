import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

namespace NodalTransfer

variable {R W M : Type*} [CommRing R] [AddCommGroup W] [AddCommGroup M]
  [Module R W] [Module R M]

def left (u : W →ₗ[R] W) (x : W) := u x - u (u x)

def edge (q : W →ₗ[R] M) (u : W →ₗ[R] W) (x : W) : M × M :=
  (q x - q (u x),q (u x))

def loc (t : R) (u : W →ₗ[R] W) (x : W) := x+(t-1) • u x

def dual (t s : R) (u : W →ₗ[R] W) (x : W) : W × W :=
    (loc s u (x - ((t-1)^2*s) • left u x), ((t-1)^3*s^2) • left u x)

def raw (t : R) (u : W →ₗ[R] W) (v : W × W) : W :=
    loc t u v.1 + (t-1) • left u v.2

theorem loc_mul (t s : R) (ts : t*s=1) (u : W →ₗ[R] W) (x : W) :
    loc t u (loc s u x) = x + ((t-1)^2*s) • left u x := by
  have h : (t-1)^2*s=(t-1)+(s-1) := by
    linear_combination (t-2)*ts
  have g : (t-1)*(s-1) = -((t-1)+(s-1)) := by linear_combination ts
  rw [h]
  simp only [loc,left,map_add,map_smul,smul_add,←mul_smul,g]
  module

theorem raw_dual (t s : R) (ts : t*s=1) (u : W →ₗ[R] W) (x : W) :
    raw t u (dual t s u x) = x := by
  simp only [raw, dual, loc_mul t s ts, left,map_sub,map_smul]
  module

theorem projector (t s : R) (ts : t*s=1) (u : W →ₗ[R] W) (v : W × W) :
    dual t s u (raw t u (dual t s u (raw t u v))) = dual t s u (raw t u v) := by
  rw [raw_dual t s ts]

end NodalTransfer
