import QuadStep
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Ring

open MvPolynomial
noncomputable section
namespace FourEnds

abbrev Poly := MvPolynomial (Fin 3) ℚ

def sextic (b c : ℚ) (x y z : Poly) := (x+y)*z^5+C b*x^5*y+C c*x*y^5

def word (x y z : Poly) (d i j : ℕ) := x^i * y^j * z^(d-i-j)

def red (l : Fin 3) (f A : Poly) : Poly :=
  7*A*pderiv l f - 2*f*pderiv l A

def lane (x y z : Poly) := word x y z 24

theorem formula (l : Fin 3) (b c : ℚ) (x y z : Poly)
    (hx : pderiv l x = 1) (hy : pderiv l y = 0) (hz : pderiv l z = 0)
    (i j : ℕ) (h : i+j ≤ 19) :
    red l (sextic b c x y z) (word x y z 19 i j) =
    (7-2*(i:ℚ)) • (lane x y z i j + c • lane x y z i (j+5)) -
      (2*(i:ℚ)) • lane x y z (i-1) (j+1) + (b*(35-2*(i:ℚ))) • lane x y z (i+4) (j+1) := by
  have h1 : 24-i-j = (19-i-j)+5 := by omega
  have h2 : 24-i-(j+5) = 19-i-j := by omega
  have h3 : 24-(i+4)-(j+1) = 19-i-j := by omega
  unfold red lane word sextic
  simp only [pderiv_mul,pderiv_pow,pderiv_C,map_add,hx,hy,hz,h1,h2,h3,Algebra.smul_def,
    map_sub,map_mul,map_natCast,map_ofNat]
  cases i with
  | zero =>
    norm_num [algebraMap_eq]
    ring
  | succ a =>
    have h4 : 24-(a.succ-1)-(j+1) = (19-a.succ-j)+5 := by omega
    rw [h4]
    norm_num [algebraMap_eq]
    ring

end FourEnds
end