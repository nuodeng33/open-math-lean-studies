import RhoZero
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Ring

open MvPolynomial
noncomputable section
namespace DoublePlane

abbrev Poly := MvPolynomial (Fin 3) ℚ

def sextic (x y z : Poly) := (x+y)*z^5+x^5*y+x*y^5

def word (x y z : Poly) (d i j : ℕ) := x^i * y^j * z^(d-i-j)

def red (l : Fin 3) (f A : Poly) : Poly :=
  3*A*pderiv l f - 2*f*pderiv l A

def lane (x y z : Poly) := word x y z 12

theorem formula (l : Fin 3) (x y z : Poly)
    (hx : pderiv l x = 1) (hy : pderiv l y = 0) (hz : pderiv l z = 0)
    (i j : ℕ) (h : i+j ≤ 7) :
    red l (sextic x y z) (word x y z 7 i j) =
    (3-2*(i:ℚ)) • (lane x y z i j + lane x y z i (j+5)) -
      (2*(i:ℚ)) • lane x y z (i-1) (j+1) + (15-2*(i:ℚ)) • lane x y z (i+4) (j+1) := by
  have h1 : 12-i-j = (7-i-j)+5 := by omega
  have h2 : 12-i-(j+5) = 7-i-j := by omega
  have h3 : 12-(i+4)-(j+1) = 7-i-j := by omega
  unfold red lane word sextic
  simp only [pderiv_mul,pderiv_pow,map_add,hx,hy,hz,h1,h2,h3,Algebra.smul_def,
    map_sub,map_mul,map_natCast,map_ofNat]
  cases i with
  | zero =>
    norm_num
    ring
  | succ a =>
    have h4 : 12-(a.succ-1)-(j+1) = (7-a.succ-j)+5 := by omega
    rw [h4]
    norm_num
    ring

end DoublePlane
end