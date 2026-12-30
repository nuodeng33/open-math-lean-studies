import KSFinalRmOptimal
import Mathlib.Tactic.FieldSimp

namespace KSFinal
namespace RealPairs

variable (p q : ℚ)

def dTrace (d : ℚ) (x : Coord) : ℚ :=
  -(x 0)^2 - d*(x 1)^2 - (x 2)^2 - d*(x 3)^2 + 2*d*x 4*x 5 + 2*d*x 6*x 7

def dFwd (x : Coord) : Coord :=
  let d := p^2 + q^2
  ![x 0, p*x 1 + q*x 3, x 2, -q*x 1 + p*x 3, d*x 4/2+x 5, d*x 4/2-x 5,
    d*x 6/2+x 7, d*x 6/2-x 7]

def dBack (x : Coord) : Coord :=
  let d := p^2 + q^2
  ![x 0, (p*x 1 - q*x 3)/d, x 2, (q*x 1 + p*x 3)/d, (x 4+x 5)/d, (x 4-x 5)/2,
    (x 6+x 7)/d, (x 6-x 7)/2]

theorem d_left (h : p^2 + q^2 ≠ 0) (x : Coord) : dBack p q (dFwd p q x) = x := by
  funext i
  fin_cases i <;> simp [dFwd,dBack] <;> field_simp <;> ring

theorem d_right (h : p^2 + q^2 ≠ 0) (x : Coord) : dFwd p q (dBack p q x) = x := by
  funext i
  fin_cases i <;> simp [dFwd,dBack] <;> field_simp <;> ring

def dCarrier (h : p^2 + q^2 ≠ 0) : Coord ≃ₗ[ℚ] Coord where
  toFun := dFwd p q
  invFun := dBack p q
  left_inv := d_left p q h
  right_inv := d_right p q h
  map_add' x y := by funext i; fin_cases i <;> simp [dFwd] <;> ring
  map_smul' r x := by funext i; fin_cases i <;> simp [dFwd] <;> ring

theorem trace_family (h : p^2 + q^2 ≠ 0) (x : Coord) :
    split (dCarrier p q h x) = dTrace (p^2 + q^2) x := by
  change split (dFwd p q x) = _
  simp [dFwd,split,dTrace]
  ring

end RealPairs
end KSFinal
