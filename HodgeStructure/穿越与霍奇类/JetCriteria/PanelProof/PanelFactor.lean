import PanelBoundary
import Mathlib.Tactic.Ring

/-! Trimming a single global class on each boundary, with all dimensions explicit. -/
namespace PanelFactor
open PanelBoundary

variable {R : Type*} [CommRing R] (x y : R)

/-- Here x is minus the divisor class and y is the parameter class. -/
def series : ℕ → R
  | 0 => 0
  | n+1 => y^n + x * series n

theorem split (a b : ℕ) :
    series x y (a+b) = y^b * series x y a + x^a * series x y b := by
  induction a with
  | zero => simp [series]
  | succ a ih =>
    rw [Nat.succ_add,series,series,ih,pow_add,pow_succ]
    ring

theorem trim {a b t : ℕ} {z : R}
    (hy : y^(b+t) = 0) (hx : x^(a+b)*z = 0) :
    series x y (a+(b+t)) * z = y^t * (x^a*z*series x y b) := by
  rw [split,split x y b t,hy]
  rw [pow_add] at hx
  calc
    _ = y^t * (x^a*z*series x y b) + (x^a*x^b*z)*series x y t := by ring
    _ = _ := by rw [hx,zero_mul,add_zero]

theorem exactCut (D : Bounds) (z : R)
    (hy : y^(D.s+1)=0) (hx : x^(D.v+1)*z=0) :
    series x y D.M * z = y^(D.s-D.q)*(x^(D.c-1)*z*series x y (D.q+1)) := by
  obtain ⟨_,hs,_,_,_,hM,hv⟩ := D.degrees
  conv_lhs => rw [hM]
  apply trim
  · rwa [show D.q+1+(D.s-D.q) = D.s+1 by omega]
  · rwa [hv]

theorem linear (n : ℕ) :
    (y-x)*series x y n = y^n - x^n := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    calc
      _ = (y-x)*y^n + x*((y-x)*series x y n) := by rw [series]; ring
      _ = _ := by rw [ih,pow_succ,pow_succ]; ring

end PanelFactor
