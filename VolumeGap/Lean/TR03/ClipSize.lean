module

public import TR03.Symmetric
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Explicit parameters for the balanced clipping argument. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Clip
open Matrix Finset
variable {ι : Type} [Fintype ι] {l : ι → ℝ} {k : ℕ}


def d (k : ℕ) : ℕ := Nat.sqrt k + 1

def a (k : ℕ) (l : ι → ℝ) : ℝ := (d k : ℝ) * rho univ k l

def b (k : ℕ) (l : ι → ℝ) : ℝ := rho univ k l / (1048576 * d k)

theorem d_pos (k : ℕ) : 0 < d k := Nat.succ_pos _

theorem d_sq (k : ℕ) : k ≤ d k ^ 2 := (Nat.lt_succ_sqrt' k).le

theorem d_le (hk : 64 ≤ k) : 2 * d k ≤ k := by
  unfold d
  have h : 8 ≤ Nat.sqrt k := Nat.le_sqrt'.mpr hk
  nlinarith [Nat.sqrt_le' k]

theorem d_le_real (hk : 64 ≤ k) : (d k : ℝ) ≤ 2 * Real.sqrt k := by
  have h₁ : (Nat.sqrt k : ℝ)^2 ≤ (k : ℝ) := by exact_mod_cast Nat.sqrt_le' k
  have h₂ : (1:ℝ) ≤ (Nat.sqrt k : ℝ) := by
    exact_mod_cast Nat.le_sqrt'.mpr (by omega : 1^2 ≤ k)
  unfold d
  rw [Nat.cast_add,Nat.cast_one]
  have h₃ := Real.sqrt_le_sqrt h₁
  rw [Real.sqrt_sq (Nat.cast_nonneg _)] at h₃
  linarith only [h₂,h₃]

theorem a_pos (hl : Positive l) (hk : k < Fintype.card ι) : 0 < a k l :=
  mul_pos (by exact_mod_cast d_pos k) (rho_pos hl (by rwa [card_univ]))

theorem b_pos (hl : Positive l) (hk : k < Fintype.card ι) : 0 < b k l := by
  have hd := d_pos k
  exact div_pos (rho_pos hl (by rwa [card_univ])) (by positivity)

theorem scale (k : ℕ) (l : ι → ℝ) :
    1048576 * (d k : ℝ) * b k l = rho univ k l := by
  have hd := d_pos k
  rw [b,mul_div_cancel₀ _ (by positivity)]

theorem budget (hl : Positive l) (hk : k < Fintype.card ι) :
    1048576 * ((k : ℝ) * b k l) ≤ a k l := by
  have hd : (k : ℝ) ≤ (d k : ℝ)^2 := by exact_mod_cast d_sq k
  rw [a,← scale k]
  linarith only [mul_le_mul_of_nonneg_right hd (b_pos hl hk).le]

theorem budget_quarter (hl : Positive l) (hk : k < Fintype.card ι) :
    (k : ℝ) * b k l ≤ a k l / 4 := by
  linarith only [budget hl hk,a_pos hl hk]

theorem y_le (hl : Positive l) (hn : k < Fintype.card ι) (hk : 64 ≤ k) :
    y k l ≤ 2^22 * Real.sqrt k * ((k : ℝ) * b k l) := by
  have h₁ : (k : ℝ) + 1 ≤ 2 * k := by
    exact_mod_cast (show k + 1 ≤ 2*k by omega)
  have h₂ : 0 < rho univ k l := rho_pos hl (by rwa [card_univ])
  change ((k : ℝ)+1) * rho univ k l ≤ _
  refine (mul_le_mul_of_nonneg_right h₁ h₂.le).trans ?_
  rw [← scale k]
  have hp : 0 ≤ (k : ℝ) * b k l := mul_nonneg (Nat.cast_nonneg _) (b_pos hl hn).le
  linarith only [mul_le_mul_of_nonneg_right (d_le_real hk) hp]

end TR03.Clip
