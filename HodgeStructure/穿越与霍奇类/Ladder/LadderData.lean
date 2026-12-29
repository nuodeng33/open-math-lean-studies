import LadderOrders
import Mathlib.Tactic.NormNum

noncomputable section
namespace SlopeOrders
variable {r m c μ N k f e : ℚ}

variable {t : ℚ}
def d (j : ℕ) : ℚ := -4 * (j:ℚ) * (267-j)
def weight (j : ℕ) : ℚ := -512+4*(j:ℚ)
def s (k t : ℚ) := 2*k*t-1

def base (k t : ℚ) : ℕ → ℚ
  | 0 => 1
  | j+1 => -(t * base k t j) / (k * d (j+1))

def y (m k t : ℚ) (j : ℕ) := m * base k t j
def a (r m k t : ℚ) (j : ℕ) := (r - j*m/t) * base k t j
def b (m k t : ℚ) (j : ℕ) := k * weight j * y m k t j
def u (r m k t : ℚ) (j : ℕ) := s k t * a r m k t j + b m k t j

theorem down (j : ℕ) : 22*weight j + d j = 4*((j:ℚ)-256)*(j+11) := by
  unfold weight d
  ring

theorem neqD (j : ℕ) (hj : j < 256) : d (j+1) ≠ 0 := by
  have h : (j:ℚ) < 256 := by exact_mod_cast hj
  dsimp [d]
  push_cast
  have hh : 0 < 267-((j:ℚ)+1) := by linarith
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by positivity)) hh.ne'

theorem noDrop (j : ℕ) (hj : j < 256) : 22*weight j + d j ≠ 0 := by
  have h : (j:ℚ) < 256 := by exact_mod_cast hj
  rw [down]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by linarith)) (by positivity)

theorem stepBase (hk : k ≠ 0) (j : ℕ) (hj : j < 256) :
    k * d (j+1) * base k t (j+1) = -t * base k t j := by
  rw [base, mul_div_cancel₀ _ (mul_ne_zero hk (neqD j hj)),neg_mul]

theorem baseNonzero (hk : k ≠ 0) (ht : t ≠ 0) {j : ℕ} (hj : j ≤ 256) :
    base k t j ≠ 0 := by
  induction j with
  | zero => simp [base]
  | succ j ih =>
    rw [base]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero ht (ih (Nat.le_of_succ_le hj))))
      (mul_ne_zero hk (neqD j hj))

end SlopeOrders
