module

public import PairC.Data

/-! PAIR-CHARTS. An explicit rational arc at infinity. The same two-by-two solve handles both pairs of coordinates. -/
@[expose] public section
namespace MultiplicationBudget.PairC
open Filter Topology Set ABCCommon
noncomputable section

namespace Turn

def lo (m t : ℝ) := 1+m*t^2
def hi (m k t : ℝ) := lo m t+k*t
def det (m k j t : ℝ) := lo m t^2 + hi m k t^2 - t*j*lo m t*hi m k t

def num (m k j w c A L t : ℝ) :=
  2*hi m k t*(2-lo m t)*w - 2*t*lo m t*(c+j*w) + t^2*hi m k t*A + 4*t^3*L

def U (m k j w c A L t : ℝ) := num m k j w c A L t / det m k j t

def C (m k j w c A L t : ℝ) :=
  -lo m t*w + t*j*lo m t/2 * U m k j w c A L t + t^2*A/2

def M (m k j w c A L t : ℝ) := t*c+lo m t*U m k j w c A L t

def numJ (m k j w c A L t : ℝ) :=
  c*(lo m t+hi m k t)*(k-j*lo m t) + A*(lo m t+hi m k t)^2/2 +
    4*t*lo m t*(1+t*j/2)*L +
    w*lo m t*(-4*m-(k+2*m*t)^2 + 2*j*k-lo m t*j^2)

def J (m k j w c A L t : ℝ) := numJ m k j w c A L t / det m k j t

variable {m k j t : ℝ} (w c A L : ℝ)

lemma pivot (hd : det m k j t ≠ 0) :
    (lo m t^2+hi m k t^2)*U m k j w c A L t =
    2*hi m k t*(C m k j w c A L t+2*w) - 2*t*lo m t*(c+j*w)+4*t^3*L := by
  have he : det m k j t * U m k j w c A L t = num m k j w c A L t :=
    mul_div_cancel₀ _ hd
  rw [C]
  rw [det,num] at he
  linear_combination he

lemma cancel (m k t : ℝ) : 4*hi m k t - (lo m t+hi m k t)^2 =
    (-4*m - (k+2*m*t)^2)*t^2 := by unfold hi lo;ring

lemma slope (m k t : ℝ) : hi m k t-lo m t = k*t := by rw [hi,add_sub_cancel_left]

end Turn

end
end MultiplicationBudget.PairC
