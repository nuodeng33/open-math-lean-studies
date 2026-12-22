module

public import SignBudget.JetSeven

@[expose] public section

/-!
# A low-degree chart of the four-product obstruction

The variables in radial are a/(1-b), c/(1-b) and 1/(1-b).
The reciprocal coordinate occurs only to degree three. The coefficient
at b=1 need not be treated here, since the optimal radius is below one.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
open Set Polynomial
open scoped Polynomial
noncomputable section
namespace SignBudget.Four

namespace Controls

def radial (y z t : ℝ) : ℝ :=
    -11239424*t^3*y^6/2197 +
    t^2*(-2408448*y^6/143 - 6021120*y^5*z/169 + 3512320*y^4/169) +
    t*(20971520*y^8/429 + 9175040*y^7*z/429 + 2064384*y^6*z^2/143 - 229376*y^6/143
      + 143360*y^5*z^3/13 - 430080*y^5*z/143 - 752640*y^4*z^2/13 - 1254400*y^4/143
      + 564480*y^3*z/13 - 103488*y^2/13) +
    8960*y^4*z^4 + 17920*y^4*z^2 + 1792*y^4 - 26880*y^3*z^3 - 16128*y^3*z
    + 22176*y^2*z^2 + 3168*y^2 - 6864*y*z + 715

theorem obs (a b c : ℝ) :
    obstructionAt (C a * Z + remainder7 b c) =
    obstruction a (b-1) (-8*a+c) (105/13-7*b) (28*a-7*c)
      (21*b-315/11) (-56*a+21*c) (175/3-35*b) (70*a-35*c) (35*b-75) := by
  have he : remainder7 b c =
      C (b-1)*X^15 + C c*X^14 + C (105/13-7*b)*X^13 + C (-7*c)*X^12 +
      C (21*b-315/11)*X^11 + C (21*c)*X^10 + C (175/3-35*b)*X^9 +
      C (-35*c)*X^8 + C (35*b-75)*X^7 + C (35*c)*X^6 + C (63-21*b)*X^5 +
      C (-21*c)*X^4 + C (7*b-35)*X^3 + C (7*c)*X^2 + C (15-b)*X + C (-c) := by
    unfold remainder7 hermite
    apply Polynomial.funext
    intro x
    simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X,eval_sub,eval_one]
    ring
  rw [he]
  unfold obstructionAt
  simp only [Z,coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow,coeff_one,coeff_X,coeff_C]
  norm_num
  congr 1 <;> ring

theorem radial_identity (y z d : ℝ) (hd : d ≠ 0) :
    -obstructionAt (C (y*d) * Z + remainder7 (1-d) (z*d)) =
      d^9 * radial y z d⁻¹ := by
  rw [obs]
  unfold obstruction radial
  field_simp
  ring

theorem rescale (a b c : ℝ) (hb : b < 1) :
    -obstructionAt (C a * Z + remainder7 b c) =
      (1-b)^9 * radial (a/(1-b)) (c/(1-b)) (1-b)⁻¹ := by
  have h₁ := (sub_pos.mpr hb).ne'
  simpa only [div_mul_cancel₀ _ h₁,sub_sub_cancel] using
    radial_identity (a/(1-b)) (c/(1-b)) (1-b) h₁

end Controls
end SignBudget.Four
