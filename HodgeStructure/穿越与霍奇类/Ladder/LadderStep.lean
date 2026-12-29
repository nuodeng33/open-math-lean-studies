import LadderData

noncomputable section
namespace SlopeOrders
variable {r m c μ N k f e : ℚ}

variable {t : ℚ}

def trend (k t : ℚ) (x : ℕ → ℚ) (j : ℕ) := t*x j + k*d (j+1)*x (j+1)

theorem gradientY (hk : k ≠ 0) (j : ℕ) (hj : j < 256) :
    trend k t (y m k t) j = 0 := by
  unfold trend y
  linear_combination m * stepBase (t:=t) hk j hj

theorem gradientA (hk : k ≠ 0) (ht : t ≠ 0) (j : ℕ) (hj : j < 256) :
    trend k t (a r m k t) j = y m k t j := by
  unfold trend a y
  push_cast
  field_simp
  linear_combination (r*t-((j:ℚ)+1)*m) * stepBase (t:=t) hk j hj

theorem gradientB (hk : k ≠ 0) (j : ℕ) (hj : j < 256) :
    trend k t (b m k t) j = -4*k*t*y m k t j := by
  have hh := gradientY (t:=t) (m:=m) hk j hj
  unfold trend at hh ⊢
  unfold b weight
  push_cast
  linear_combination k*(-512+4*((j:ℚ)+1))*hh

theorem gradientU (hk : k ≠ 0) (ht : t ≠ 0) (j : ℕ) (hj : j < 256) :
    trend k t (u r m k t) j = -(2+s k t)*y m k t j := by
  have h1 := gradientA (r:=r) (m:=m) hk ht j hj
  have h2 := gradientB (m:=m) (t:=t) hk j hj
  unfold trend at h1 h2 ⊢
  unfold u s
  linear_combination (2*k*t-1)*h1 + h2

theorem boundary : d 256 = -11264 ∧ weight 256 = 512 ∧
    22*weight 256 + d 256 = 0 := by norm_num [d,weight]

end SlopeOrders
