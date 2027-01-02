module

public import LogRank.Helio
public import LogRank.BrookRatesTime

/-! A rectangular covariance frame with common time labels for either spectral speed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.AxisFlow

open Finset Matrix Jet Compression Square Square.Fast Square.Fast.Brook Real
open scoped Classical
variable {I J Z : Type} [Fintype I] [Fintype J] [Fintype Z]
    {V : Matrix I J ℝ} {F : Matrix I I ℝ}
    {a N i o h : ℕ} {κ t n : ℝ}

def cutoff (a : ℕ) (κ : ℝ) (i : ℕ) := (((16:ℝ)^(a*i)*κ)^2)⁻¹

def ridge (a : ℕ) (κ t : ℝ) := ((κ * exp ((a:ℝ)*t))^2)⁻¹

def axes (V : Matrix I J ℝ) := (Arc.Sharp.axis V).O

def clock (V : Matrix I J ℝ) (a : ℕ) (κ : ℝ) (N : ℕ) :=
  Helio.slot V (cutoff a κ) N

def x (V : Matrix I J ℝ) (a : ℕ) (κ t : ℝ) (k : I) :=
  κ * exp ((a:ℝ)*t) * √((Arc.Sharp.axis V).d k)

def j (V : Matrix I J ℝ) (a : ℕ) (κ t : ℝ) (k : I) :=
  x V a κ t k ^ 2 / (1 + x V a κ t k ^ 2)

def m (N i : ℕ) (t : ℝ) :=
  if i ≤ N then W (bandTime (N+1)) i t else 0

theorem cutoff_pos (a : ℕ) (hk : 0 < κ) (i : ℕ) : 0 < cutoff a κ i := by
  unfold cutoff
  positivity

theorem cutoff_anti (a : ℕ) (hk : 0 < κ) : Antitone (cutoff a κ) := by
  intro i o hio
  unfold cutoff
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
      (Nat.mul_le_mul_left a hio)) hk.le) _

theorem ridge_pos (a : ℕ) (hk : 0 < κ) (t : ℝ) : 0 < ridge a κ t := by
  unfold ridge
  positivity

theorem clock_bound (V : Matrix I J ℝ) (a : ℕ) (κ : ℝ) (N : ℕ) (k : I) :
    clock V a κ N k ≤ N+1 :=
  Helio.slot_bound _ _ _ _

theorem clock_le (V : Matrix I J ℝ) (a : ℕ) (hk : 0 < κ) (hi : i ≤ N) (k : I) :
    clock V a κ N k ≤ i ↔ cutoff a κ i ≤ (Arc.Sharp.axis V).d k :=
  Helio.slot_le V (cutoff_anti a hk) hi k

theorem x_sq (V : Matrix I J ℝ) (a : ℕ) (κ t : ℝ) (k : I) :
    x V a κ t k ^ 2 = (κ * exp ((a:ℝ)*t))^2 * (Arc.Sharp.axis V).d k := by
  rw [x,mul_pow,sq_sqrt ((Arc.Sharp.axis V).nn k)]

theorem j_nonneg (V : Matrix I J ℝ) (a : ℕ) (κ t : ℝ) (k : I) :
    0 ≤ j V a κ t k := by
  unfold j
  positivity

theorem j_le_one (V : Matrix I J ℝ) (a : ℕ) (κ t : ℝ) (k : I) :
    j V a κ t k ≤ 1 := by
  rw [j,div_le_one (by positivity)]
  exact le_add_of_nonneg_left zero_le_one

theorem j_le_sq (V : Matrix I J ℝ) (a : ℕ) (κ t : ℝ) (k : I) :
    j V a κ t k ≤ x V a κ t k ^ 2 :=
  div_le_self (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))

theorem m_nonneg (N i : ℕ) (t : ℝ) : 0 ≤ m N i t := by
  unfold m
  split
  · exact (W_pos _ _ _).le
  exact le_rfl

theorem m_le_one (i : ℕ) (ht : t ≤ bandTime (N+1)) : m N i t ≤ 1 := by
  unfold m
  split
  · exact W_le_one _ ht
  exact zero_le_one

end LogRank.AxisFlow
