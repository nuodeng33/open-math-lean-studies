module

public import LogRank.JetAdvTest

/-! Summing the normalized probe estimate over auxiliary columns has no dimension loss. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

variable {X I : Type} [Fintype Z] (z : X → Z → ℝ)
  (R : X → Matrix (Key Z d) (Key Z d) ℝ) (x : X) {S : ℝ}

theorem adv_base_probe (hS : 0 < S) (w : Key (W Z d) d → ℝ) :
    probe (advBase z x (B z R S x)) (R x) w ≤ (S^2)⁻¹ * (w ⬝ᵥ w) := by
  have ht (p : Key Z d) :
      test (advBase z x (B z R S x)) (tens ((R x).col p) w) =
      let v := mix ((h z R x).col p) ((B z R S x)ᵀ *ᵥ w)
      (((2:ℝ)^d)⁻¹)^2 * ((v - E z x *ᵥ v) ⬝ᵥ (v - E z x *ᵥ v)) := by
    rw [test,adv_base_tens]
    simp only [h_col,smul_dotProduct,dotProduct_smul,smul_eq_mul,sq,mul_assoc]
  simp only [probe,ht,← Finset.mul_sum]
  apply adv_normalize
  rw [← mul_assoc,← div_eq_mul_inv]
  exact append_probe z R x hS w

variable [Fintype I]

theorem adv_probe {n : ℕ} (hn : 8 ≤ n) (w : Key (W Z d) d × I → ℝ) (hw : w ⬝ᵥ w = 1) :
    probe (advBlock (advBase z x (B z R ((n:ℝ)^32) x)) I) (R x) w ≤ ((n:ℝ)^64)⁻¹ := by
  have hn' : 0 < n := by omega
  have hs : 0 < (n:ℝ)^32 := by positivity
  apply (adv_block_probe_le _ _ (adv_base_probe z R x hs) w).trans_eq
  rw [hw,mul_one,← pow_mul,show (32:ℕ)*2 = 64 by norm_num]

end LogRank.Jet
