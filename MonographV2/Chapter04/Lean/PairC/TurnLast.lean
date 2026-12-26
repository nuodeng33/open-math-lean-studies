module

public import PairC.TurnRows

/-! PAIR-CHARTS. Linear resolution of the last square equation with a movable seventh row. -/
@[expose] public section
namespace MultiplicationBudget.PairC
open Filter Topology Set ABCCommon
noncomputable section

namespace Turn

def solved (p q k r L t J₁ J₂ M₂ C₁ : ℝ) :=
  (r*k*(p+q)-2*t*(J₁*M₂-C₁*J₂)+4*t*L)/(4*q)

lemma final_row {p q k r t M₁ M₂ C₁ C₂ J₁ J₂ : ℝ}
    (j L d R : ℝ) (ht : t ≠ 0) (hq : q ≠ 0) (hk : q-p = k*t)
    (ha : M₁+C₁ = t^2*J₁) (hb : M₂+C₂ = t^2*J₂) :
    let s := solved p q k r L t J₁ J₂ M₂ C₁
    2*(C₁/t)*(C₂/t) - (-r*t^2)*(q/t^2)^2 + 2*(2/t)*(q/t^2)*(-s*t^2) =
    2*(M₁/t)*(M₂/t) - (-r*t^2)*(p/t^2)^2 + 2*j*(p/t^2)*(-s*t^2) -
      4*((L-j*p*s/2-p*d*R)-p/t^2*(-d*(t^2*R))) := by
  let s := solved p q k r L t J₁ J₂ M₂ C₁
  have hs : 4*q*s = r*k*(p+q)-2*t*(J₁*M₂-C₁*J₂)+4*t*L :=
    mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hq)
  dsimp only
  generalize he : solved p q k r L t J₁ J₂ M₂ C₁ = w
  change s = w at he
  subst w
  field_simp
  linear_combination -4*M₂*ha + 4*C₁*hb + 2*r*(p+q)*hk - 2*t*hs

lemma limit_zero (k r L J₁ J₂ M₂ C₁ : ℝ) :
    solved 1 1 k r L 0 J₁ J₂ M₂ C₁ = k*r/2 := by
  unfold solved
  ring

end Turn

end
end MultiplicationBudget.PairC
