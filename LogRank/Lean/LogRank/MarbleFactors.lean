module

public import LogRank.MarbleNumbers

/-! Separate the powers of the activation parameter from all degree costs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Marble

open Real Finset Square.Fast.Brook
open scoped Classical
variable {K d h j N : ℕ} {J ρ ε δ b κ₀ κ₁ T t u : ℝ}

namespace Window

variable (x : Window K d h j N J ρ ε δ b κ₀ κ₁ t)
include x

theorem kpow (n : ℕ) : ((K:ℝ)^n)⁻¹ = exp (-((n:ℝ)*Real.log (K:ℝ))) := by
  rw [exp_neg,exp_natCast_mul,exp_log (by exact_mod_cast x.posK)]

theorem factor : Cap (((K:ℝ)^1000)⁻¹) (-J) := by
  rw [x.kpow,x.size,Nat.cast_ofNat]
  exact Cap.exponential _

theorem regularizer : Cap (Drift.regularizer K) (pad J - 2/5*J) := by
  rw [Drift.regularizer,div_eq_mul_inv,x.kpow,Nat.cast_ofNat]
  refine ((x.small (by norm_num) (by norm_num)).mul (Cap.exponential _)).weak ?_
  linarith only [x.size]

theorem coefficient : Cap (Drift.coefficient K d h) (6*pad J - 2*J) := by
  have hh : Cap ((2:ℝ)^h-1) (pad J) :=
    (x.base_pow (by norm_num) (by norm_num) le_rfl).cut
      (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (sub_le_self _ zero_le_one)
  rw [Drift.coefficient]
  have hc := (x.small (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).mul hh
  exact (x.norm.sq.mul (hc.mul x.factor.sq)).weak (by linarith only)

theorem amp0 : Cap (Virga.amp 1 κ₀ t) t := by
  rw [Virga.amp,Nat.cast_one,one_mul]
  exact (x.left.mul (Cap.exponential _)).weak (by linarith only)

theorem amp1 : Cap (Virga.amp 2 κ₁ t) (2*t - 1/5*J) := by
  rw [Virga.amp,Nat.cast_ofNat,x.right]
  exact ((Cap.exponential _).mul (Cap.exponential _)).weak (by linarith only)

theorem half : Cap (Virga.amp 1 κ₀ t / 2) t :=
  x.amp0.cut (div_nonneg x.amp0.nonneg (by norm_num))
    (div_le_self x.amp0.nonneg (by norm_num))

theorem bands : Cap ((16:ℝ)^j) (pad J + 3*J) :=
  ((x.small (by norm_num : (0:ℝ) ≤ 16) (by norm_num)).mul
    (Cap.exponential _)).cut (by positivity) x.index

theorem residual : Cap (Mica.remainder h j ε b) (4*pad J - 7*J) := by
  rw [Mica.remainder,Mica.weightOf]
  have hp := x.power h le_rfl
  exact (x.amp.mul (((x.eps.mul x.root).mul (hp.mul x.bands)).mul hp)).weak
    (by linarith only)

end Window

end LogRank.Marble
