module

public import LogRank.WeightTollBase

/-! The charge carried to the next round absorbs the additional rescaling. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.WeightToll

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression Square Grade Rounds
variable {X Z : Type} {j d D k G B n m a : ℕ} {w : Z → ℕ} {c ε S γ β : ℝ}
    {z : X → Z → ℝ}

variable [Fintype Z]
theorem forward (hb : 2 ≤ B) (w : Z → ℕ) (G : ℕ) (v : Z → ℝ) :
    en v ≤ en (bill B G w v) := by
  rw [en_sum,en_sum]
  refine sum_le_sum fun i _ => ?_
  rw [bill,mul_pow]
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (one hb _ _))

theorem initial (hb : 2 ≤ B) (hG : 1 ≤ G) (hw : RangeOK w G) (v : Z → ℝ) :
    en (bill B G w v) ≤ (B:ℝ)^2*en v := by
  rw [en_sum,en_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [bill,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans (one hb _ _))
    (small hb (hw i).2 hG) _) (sq_nonneg _)

theorem relax (hb : 2 ≤ B) (hG : 1 ≤ G) (w : Z → ℕ) (v : Z → ℝ) :
    en (bill B (2*G) w v) ≤ en (bill B G w v) := by
  rw [en_sum,en_sum]
  refine sum_le_sum fun i _ => ?_
  rw [bill,bill,mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (zero_le_one.trans (one hb _ _)) (down hb hG _) _) (sq_nonneg _)

theorem shift (hb : 2 ≤ B) (hG : 1 ≤ G) (w : Z → ℕ) (v : Z → ℝ) (c : ℝ) :
    en (bill B (65536*G) w (grow B G w c * v)) ≤ c^2*en (bill B (2*G) w v) := by
  rw [en_sum,en_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [bill,Pi.mul_apply,grow,bill,
    show toll B (65536*G) (w i) * (c * toll B (4*G) (w i) * v i) =
      c * (toll B (65536*G) (w i) * toll B (4*G) (w i) * v i) by ring,
    mul_pow,mul_pow _ (v i),mul_pow _ (v i)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans (one hb _ _))
      (zero_le_one.trans (one hb _ _))) (recur hb hG _) 2) (sq_nonneg _)) (sq_nonneg _)

theorem active (B G : ℕ) (w : Z → ℕ) (U : ℕ) (u : Z → ℕ)
    (h : Width B U u z) (c : ℝ) : Width B U u (inflate (grow B G w c) z) := by
  apply h.mono
  rintro i ⟨x,hx⟩
  exact ⟨x,fun he => hx (by rw [inflate,Pi.mul_apply,he,mul_zero])⟩

end LogRank.WeightToll
