module

public import LogRank.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-! Estimate the terms omitted from one row of a subset expansion. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset
variable {n m : ℕ}

def retained (u : Fin n → ℝ) : ℝ :=
  ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => n ≤ 64*S.card),
    ∏ j ∈ S, u j

private theorem small_term {u : Fin n → ℝ} (hu : ∀ j, |u j| ≤ 1/2)
    (S : Finset (Fin n)) (hs : S.card ≤ m) :
    (∏ j ∈ S, u j) ≤ (16:ℝ)^m * ∏ _ ∈ S, (1/32:ℝ) := by
  apply (le_abs_self _).trans
  rw [abs_prod,prod_const]
  calc
    _ ≤ ∏ _ ∈ S, (1/2:ℝ) :=
      prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => hu j)
    _ = (16:ℝ)^S.card * (1/32:ℝ)^S.card := by
      rw [prod_const,← mul_pow]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs) (by positivity)

private theorem small_cost (hn : n = 64*m) :
    (16:ℝ)^m * (1 + 1/32:ℝ)^n ≤ 2^(7*m) := by
  rw [hn,pow_mul,← mul_pow,pow_mul (2:ℝ) 7 m]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

theorem retained_lower (hn : n = 64*m) (u : Fin n → ℝ) (hu : ∀ j, |u j| ≤ 1/2) :
    (∏ j, (1 + u j)) ≤ retained u + 2^(7*m) := by
  let L := (univ : Finset (Finset (Fin n))).filter (fun S => ¬ n ≤ 64*S.card)
  have hs : (∑ S ∈ L, ∏ j ∈ S, u j) ≤ (2:ℝ)^(7*m) := by
    calc
      _ ≤ ∑ S ∈ L, (16:ℝ)^m * ∏ _ ∈ S, (1/32:ℝ) := by
        apply sum_le_sum
        intro S hS
        have := (mem_filter.mp hS).2
        exact small_term hu S (by omega)
      _ ≤ ∑ S : Finset (Fin n), (16:ℝ)^m * ∏ _ ∈ S, (1/32:ℝ) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ L) fun S _ _ =>
          mul_nonneg (by positivity) (prod_nonneg fun _ _ => by norm_num)
      _ = (16:ℝ)^m * (1 + 1/32:ℝ)^n := by
        rw [← mul_sum,← powerset_univ,← prod_one_add,prod_const,card_univ,Fintype.card_fin]
      _ ≤ _ := small_cost hn
  rw [prod_one_add,powerset_univ,← sum_filter_add_sum_filter_not _
    (fun S : Finset (Fin n) => n ≤ 64*S.card)]
  exact add_le_add le_rfl hs

end LogRank.BlockLift
