module

public import LogRank.BlockEnergy
public import Mathlib.Tactic.Linarith

/-! An independent set bound from a Walsh multiplier. No eigenvalue computation is assumed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset
variable {n m : ℕ}


theorem independence (w : Square n → ℝ) (A : Finset (Square n))
    (hk : 1 ≤ w (origin n)) (hl : ∀ z, -1 ≤ 2^(m*m) * w z)
    (h : ∀ x ∈ A, ∀ y ∈ A, ∑ z, w z * (phi z x * phi z y) = 0) :
    2^(m*m) * A.card ≤ Fintype.card (Square n) := by
  by_cases ha : A.card = 0
  · simp [ha]
  have hs : ∑ z, w z * score A z = 0 := by
    rw [score_sum]
    exact sum_eq_zero fun x hx => sum_eq_zero fun y hy => h x hx y hy
  have hh : score A (origin n) = (A.card:ℝ)^2 := by simp [score,phi_origin]
  let c : ℝ := 2^(m*m)
  have hc : 0 < c := by unfold c; positivity
  have ho (z : Square n) : 0 ≤ c*w z + 1 := by
    unfold c
    linarith only [hl z]
  have h₁ : c * (A.card:ℝ)^2 ≤ ∑ z, (c*w z + 1) * score A z := by
    rw [← hh]
    refine le_trans ?_ (single_le_sum (f := fun z => (c*w z + 1)*score A z)
      (fun z _ => mul_nonneg (ho z) (score_nn A z)) (mem_univ (origin n)))
    exact mul_le_mul_of_nonneg_right
      (le_trans (le_mul_of_one_le_right hc.le hk) (le_add_of_nonneg_right zero_le_one))
      (score_nn _ _)
  simp only [add_mul,one_mul,mul_assoc,sum_add_distrib,← mul_sum,hs,mul_zero,zero_add,
    parseval] at h₁
  rw [sq,← mul_assoc] at h₁
  have hp : (0:ℝ) < A.card := by exact_mod_cast Nat.pos_of_ne_zero ha
  have h₂ := le_of_mul_le_mul_right h₁ hp
  unfold c at h₂
  exact_mod_cast h₂

end LogRank.BlockLift
