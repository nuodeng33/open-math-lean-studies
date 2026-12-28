module

public import Packing.Coin

@[expose] public section
namespace MultiplicationBudget.Packing
open Polynomial CutRanks Variations
noncomputable section

open Finset
open scoped BigOperators

variable {N H : ℕ} [NeZero N] {ι : Type} [Fintype ι] [Nonempty ι]

def multiples (H a : ℕ) (j : Fin H) := a*j.val
def gapLoss (x : ι → ℕ) (t : ZMod N) := 𝔼 i, loss (root t^x i)
def kernel (H : ℕ) (x : ι → ℕ) (t : ZMod N) :=
  1/(H:ℝ) + 𝔼 i, ‖transform N (multiples H (x i)) t‖^2

def factorCost (H : ℕ) : ℝ := 8*(H:ℝ)^4

lemma level_loss (x : ι → ℕ) (t : ZMod N) : 0 ≤ gapLoss x t :=
  avg_ge fun _ => loss_nonneg (unit_power ..)

lemma kernel_basic (H : ℕ) (x : ι → ℕ) (t : ZMod N) : 1/(H:ℝ) ≤ kernel H x t :=
  le_add_of_nonneg_right (avg_ge fun _ => sq_nonneg _)

lemma kernel_nonneg (H : ℕ) (x : ι → ℕ) (t : ZMod N) : 0 ≤ kernel H x t :=
  le_trans (by positivity) (kernel_basic H x t)

variable [NeZero H]

lemma short_transform (a : ℕ) (t : ZMod N) :
    1-8*(H:ℝ)^2*loss (root t^a) ≤ ‖transform N (multiples H a) t‖^2 := by
  simpa only [transform,multiples,pow_mul] using short_average (H := H) (unit_power t a)

lemma kernel_near (x : ι → ℕ) (t : ZMod N) :
    1-8*(H:ℝ)^2 * gapLoss x t ≤ kernel H x t - 1/(H:ℝ) := by
  rw [kernel,add_sub_cancel_left]
  have le := avg_mono (fun i => short_transform (H := H) (x i) t)
  rw [Finset.expect_sub_distrib,Fintype.expect_const,←Finset.mul_expect] at le
  exact le

theorem kernel_bound (x : ι → ℕ) (t : ZMod N) :
    Real.exp (-(factorCost H * gapLoss x t)) ≤ kernel H x t := by
  have pos : 0 < (H:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne H)
  have nn := level_loss x t
  rcases le_or_gt (8*(H:ℝ)^2*gapLoss x t) (1/(H:ℝ)) with le|gt
  · have small : Real.exp (-(factorCost H * gapLoss x t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold factorCost; positivity))
    linarith only [le,small,kernel_near (H := H) x t]
  apply le_trans _ (kernel_basic H x t)
  rw [Real.exp_neg,←one_div]
  apply one_div_le_one_div_of_le pos
  apply le_trans _ (Real.add_one_le_exp _)
  have lt := (div_lt_iff₀ pos).mp gt
  unfold factorCost
  linarith only [mul_lt_mul_of_pos_right lt pos]

end
end MultiplicationBudget.Packing
