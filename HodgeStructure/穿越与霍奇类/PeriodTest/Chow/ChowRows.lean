import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The two lowering derivations on three columns of a ternary form. -/
namespace ChowRows

variable {K : Type*} [Field K] [Algebra ℚ K]
variable {D E : Derivation ℚ K K}

structure Col (D E : Derivation ℚ K K) where
  a : K
  b : K
  c : K
  ha : D a = b
  hb : D b = 0
  hc : D c = 0
  ga : E a = 0
  gb : E b = c
  gc : E c = 0

variable (w x y : Col D E)

def L := x.a * y.b - x.b * y.a
def T := w.a * (x.b * y.c - x.c * y.b) -
    w.b * (x.a * y.c - x.c * y.a) + w.c * L x y
def C := x.a * L w y
def U := x.b / x.a
def S := x.c / x.a

theorem dL : D (L x y) = 0 := by
  simp only [L,map_sub,Derivation.leibniz,smul_eq_mul,Col.ha,Col.hb]
  ring

theorem dT : D (T w x y) = 0 := by
  simp only [T,map_sub,map_add,Derivation.leibniz,smul_eq_mul,Col.ha,Col.hb,Col.hc,dL]
  ring

theorem eT : E (T w x y) = 0 := by
  simp only [T,L,map_sub,map_add,Derivation.leibniz,smul_eq_mul,Col.ga,Col.gb,Col.gc]
  ring

theorem dU : D (U x) = -(U x)^2 := by
  simp only [U,Derivation.leibniz_div,smul_eq_mul,Col.ha,Col.hb]
  simp only [div_eq_mul_inv]
  ring

theorem eU : E (U x) = S x := by
  simp only [U,S,E.leibniz_div_const _ _ x.ga,smul_eq_mul,x.gb]
  simp only [div_eq_mul_inv]
  ring

theorem dS : D (S x) = -U x * S x := by
  simp only [S,U,Derivation.leibniz_div,smul_eq_mul,Col.ha,Col.hc]
  simp only [div_eq_mul_inv]
  ring

theorem dC (hx : x.a ≠ 0) : D (C w x y) = U x * C w x y := by
  simp only [C,U,Derivation.leibniz,smul_eq_mul,x.ha,dL]
  field_simp
  ring

theorem deL (hx : x.a ≠ 0) :
    D (E (L x y)) = U x * E (L x y) - S x * L x y := by
  simp only [L,U,S,map_sub,map_add,map_zero,Derivation.leibniz,smul_eq_mul,
    Col.ga,Col.gb,Col.ha,Col.hb,Col.hc]
  field_simp
  ring

theorem deC (hx : x.a ≠ 0) :
    D (E (C w x y)) = 2 * U x * E (C w x y) - S x * C w x y - T w x y := by
  simp only [C,T,L,U,S,map_sub,map_add,map_zero,Derivation.leibniz,smul_eq_mul,
    Col.ga,Col.gb,Col.ha,Col.hb,Col.hc]
  field_simp
  ring

end ChowRows