module

public import LogRank.PrismLiftBall
public import LogRank.PrismLiftCut

/-! Restore the residual on the right while retaining operator control of the original product. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PrismLift

open Finset Real Matrix Jet Moment
open scoped Classical
variable {K e q m : ℕ}

variable {H L Z I Y : Type} [Fintype H] [Fintype L] [Fintype Z] [Fintype I]
    {Q : Matrix Z (H × L) ℝ} {U : Finset Y}

open Compression Module

theorem op_of_unit {a : ℝ} {A : Matrix I L ℝ} (ha : 0 ≤ a)
    (h : ∀ w : L → ℝ, w ⬝ᵥ w = 1 → test A w ≤ a^2) : opLE A a := by
  by_contra hh
  let p := principalOf hh
  have hc := h p.w p.unit
  rw [test_cov,p.eigen,dotProduct_smul,smul_eq_mul,p.unit,mul_one] at hc
  exact (pow_lt_pow_left₀ p.large ha (by decide : 2 ≠ 0)).not_ge hc

theorem combine {R : Matrix H I ℝ} {B : Matrix H L ℝ} {z : Z → ℝ}
    {W : Angle.Functions L} {P : Angle.Frame W}
    (hr : Angle.mass R ≤ 1)
    (he : flat B = Qᵀ *ᵥ z) (hz : z ⬝ᵥ z ≤ 1)
    (hl : ∀ w : L → ℝ, test B (w-P.op *ᵥ w) ≤ 1/(K:ℝ)^2400 * (w ⬝ᵥ w))
    (ht : ∀ x, x ⬝ᵥ x ≤ 1 → probe Q R (P.B *ᵥ x) ≤ 1/(K:ℝ)^2400) :
    opLE (Rᵀ * B) (2/(K:ℝ)^1200) := by
  apply op_of_unit (by positivity)
  intro w hw
  let y := P.op *ᵥ w
  have h₁ : test (Rᵀ * B) y ≤ 1/(K:ℝ)^2400 := by
    apply (response_le R y he hz).trans
    have hx : (P.Bᵀ *ᵥ w) ⬝ᵥ (P.Bᵀ *ᵥ w) ≤ 1 :=
      ((dim_frame_basis P).trans w).trans_eq hw
    have hh := ht _ hx
    rw [mulVec_mulVec] at hh
    exact hh
  have h₂ : test (Rᵀ * B) (w-y) ≤ 1/(K:ℝ)^2400 := by
    have hh := hl w
    rw [hw,mul_one] at hh
    rw [test,← mulVec_mulVec]
    exact (input_short hr _).trans hh
  have hs := en_add ((Rᵀ * B) *ᵥ y) ((Rᵀ * B) *ᵥ (w-y))
  rw [← mulVec_add,add_sub_cancel] at hs
  refine hs.trans ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
  rw [div_pow,← pow_mul, show 1200*2=2400 by decide]
  ring

end LogRank.PrismLift
