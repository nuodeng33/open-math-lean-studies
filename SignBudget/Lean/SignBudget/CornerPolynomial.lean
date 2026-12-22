module

public import SignBudget.JetSeven

@[expose] public section

/-!
# Normalization of the four-product obstruction at zero intercept

The variable x measures the squared top coefficient in units of 10⁻⁸.
The variable r measures the slope in units of 10⁻¹². All displayed
finite decimals stand for exact rational numbers.
-/

set_option autoImplicit false
open Set Polynomial Filter Topology
open scoped Polynomial
noncomputable section
namespace SignBudget.Four.Corner

def center : ℝ := 0.23509968641
def lo : ℝ := 0.408400060469
def shift (y : ℝ) : ℝ := 100000000 * (y^2-center^2)
def index (b : ℝ) : ℝ := 1000000000000 * (b-lo)

def raw (z b : ℝ) : ℝ :=
  (51838215*(1-b)^9 +
  z*(-347469408 +1855133280*b -3833942112*b^2 +3504140640*b^3
    -618377760*b^4 -1360431072*b^5 +1030629600*b^6 -229683168*b^7) +
  z^2*(1000726272 -2626041600*b +2003688960*b^2 -262080000*b^3
    +13628160*b^4 -129921792*b^5) +
  z^3*(-1708277760 +1453670400*b -116293632*b^2) +
  z^4*3544186880) / 72501

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 3000 in
theorem raw_eq (a b : ℝ) :
    -obstructionAt (C a*Z + remainder7 b 0) = raw (a^2) b := by
  have hid : ((X:Poly)^2-1)^7*(C b*X+C (0:ℝ)) =
      C b*(X^15 - C 7*X^13 + C 21*X^11 - C 35*X^9 +
        C 35*X^7 - C 21*X^5 + C 7*X^3-X) := by
    simp only [map_ofNat,map_zero]
    ring
  rw [remainder7,hid]
  unfold obstructionAt
  simp only [Z,hermite,coeff_add,coeff_sub,coeff_C_mul,
    coeff_X_pow,coeff_X,coeff_one]
  norm_num
  unfold obstruction raw
  ring

end SignBudget.Four.Corner
