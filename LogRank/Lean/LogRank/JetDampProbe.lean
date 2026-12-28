module

public import LogRank.JetDampBill
public import LogRank.JetDampTest

/-! The damped residual test has a summed probe estimate without degree loss. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {X Z I : Type} [Fintype Z] {d : ℕ} (z : X → Z → ℝ)
  (R : X → Matrix (Key Z d) (Key Z d) ℝ) (x : X) {S : ℝ}

theorem damp_base_probe_loss (hS : 0 < S) (w : Key (W Z d) d → ℝ) :
    let C := B ((2:ℝ) • z) R S x
    probe (dampBase z x C) (R x) w ≤ (S^2)⁻¹ * (w ⬝ᵥ w - test Cᵀ w) := by
  simp only [probe,test,damp_base_tens]
  exact damp_append_probe_loss z R x hS w

theorem damp_base_probe (hS : 0 < S) (w : Key (W Z d) d → ℝ) :
    probe (dampBase z x (B ((2:ℝ) • z) R S x)) (R x) w ≤ (S^2)⁻¹ * (w ⬝ᵥ w) :=
  (damp_base_probe_loss z R x hS w).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (test_nonneg _ _)) (by positivity))

theorem damp_probe [Fintype I] {n : ℕ} (hn : 8 ≤ n)
    (w : Key (W Z d) d × I → ℝ) (hw : w ⬝ᵥ w = 1) :
    probe (advBlock (dampBase z x (B ((2:ℝ) • z) R ((n:ℝ)^32) x)) I) (R x) w ≤
      ((n:ℝ)^64)⁻¹ := by
  have hn' : 0 < n := by omega
  have hs : 0 < (n:ℝ)^32 := by positivity
  apply (adv_block_probe_le _ _ (damp_base_probe z R x hs) w).trans_eq
  rw [hw,mul_one,← pow_mul,show (32:ℕ)*2 = 64 by norm_num]

end LogRank.Jet
