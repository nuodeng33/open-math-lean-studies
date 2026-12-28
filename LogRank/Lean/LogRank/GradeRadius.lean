module

public import LogRank.GradeLift

/-! An asymmetric split pays a bounded dilation over the whole stage. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade

open Finset Matrix Jet Moment
open scoped Classical
variable {X Y Z I L V : Type} {d k G B t b r n : ℕ}

open Rounds Compression
variable {V' : Type} [Fintype Z] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {w : Z → ℕ} {u : V → ℕ} {u' : V' → ℕ}
variable [Fintype I] {γ β : ℝ} {P : X → Y → Matrix (Key Z d) I ℝ}
    {R : X → Square.Op Z d} {U T : X → Finset Y}

variable {v C j K m a : ℕ}
set_option exponentiation.threshold 70000


variable {g : X → Y → Bool}


theorem charge_scale (hk : 1 ≤ k) (hv : (2*k+2)^65536 ≤ v) (hb : b = v^k)
    (j : ℕ) : (↑(2*k):ℝ)*(cutScale (b^16))^2 ≤ allowance b v j := by
  have h₁ := budget_horizon hv
  have h₂ := budget_base hk hv hb
  have hh := budget_param hk hb
  apply le_trans _ (allowance_ge (by omega : 1 ≤ v) b j)
  rw [cutScale,mul_pow,Nat.cast_pow,← pow_mul,← pow_mul]
  have h₃ : (2:ℝ)^2 ≤ b := by exact_mod_cast (by omega : 2^2 ≤ b)
  apply le_trans (mul_le_mul (Nat.cast_le.mpr (h₁.trans hh))
    (mul_le_mul_of_nonneg_right h₃ (by positivity)) (by positivity) (by positivity))
  rw [← pow_succ',← pow_succ']

theorem beta_scale (hk : 1 ≤ k) (hv : (2*k+2)^65536 ≤ v) :
    ((1+(2*(k:ℝ))⁻¹)^2)^(2*k)*2 ≤ v := by
  have ha : 32 ≤ v :=
    (Nat.pow_le_pow_left (by omega : 2 ≤ 2*k+2) 5).trans
      ((Nat.pow_le_pow_right (by omega : 0 < 2*k+2) (by decide : 5 ≤ 65536)).trans hv)
  rw [← pow_mul,Nat.mul_comm 2 (2*k),pow_mul]
  apply (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (budget_beta hk) 2) (by norm_num : (0:ℝ) ≤ 2)).trans
  exact_mod_cast ha

theorem radius_next (hk : 1 ≤ k) (hv : (2*k+2)^65536 ≤ v) (hb : b = v^k)
    (hv' : ∀ x, en (z x) ≤ allowance b v j)
    (hl : ∀ x, en (z' x) ≤ ((1+(2*(k:ℝ))⁻¹)^2)^(2*k) *
      (en (z x)+(↑(2*k):ℝ)*(cutScale (b^16))^2)) (x : X) :
    en (raised v z' x) ≤ allowance b v (j+1) := by
  change en ((v:ℝ)^16 • ((v:ℝ)^16 • z' x)) ≤ _
  rw [Square.en_factor,Square.en_factor]
  have hs := (hl x).trans (mul_le_mul_of_nonneg_left
    (add_le_add (hv' x) (charge_scale hk hv hb j)) (by positivity))
  rw [← two_mul,← mul_assoc] at hs
  have ha : 0 ≤ allowance b v j := by unfold allowance; positivity
  have hr := hs.trans (mul_le_mul_of_nonneg_right (beta_scale hk hv) ha)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (by positivity))
    (by positivity)).trans_eq
  rw [allowance,allowance,pow_succ _ j]
  ring

end LogRank.Grade
