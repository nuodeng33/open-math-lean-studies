module

public import DiffuseObstruction.Parameters

@[expose] public section
namespace MultiplicationBudget.DiffuseObstruction
open Packing Packing.Scale Pools CutRanks Variations AlgebraicBoundary Finset SharpLimits Specialization
noncomputable section

open Filter Topology SecondTerm

structure Window (K h R j n t : ℕ) : Prop where
  scale : Efficient n (totalCost n) h t
  size : Large h R j t
  cap : 2^steps h t ≤ 2^rate h*n
  time : 2*K ≤ t
  low : 8*(h:ℝ)^2*t ≤ T n
  high : T n ≤ steps h t

variable {n h R j t r p K : ℕ} {γ C₀ C η : ℝ}

theorem Parameters.windows (par : Parameters K h R j γ C₀ C η) :
    ∀ᶠ n : ℕ in atTop, Window K h R j n (cycles n h) := by
  have ph : 0 < h := by have := par.large;omega
  have hr : 0 < R := by have := par.wide;omega
  have flow := SharpLimits.cycles_grow ph
  filter_upwards [eventually_gt_atTop 0,T_atTop.eventually_gt_atTop 0,
      full_scale par.large,flow.eventually (eventually_large ph hr j),
      flow.eventually_ge_atTop (2*K)] with n hn tn scale big tm
  obtain ⟨hi,lo,_⟩ := time ph tn
  refine ⟨scale,big,(cap ph hn tn).2,tm,?_,hi⟩
  have t₂ : (2:ℝ) ≤ cycles n h := by
    exact_mod_cast (show 2 ≤ cycles n h by have := big.time;omega)
  unfold steps rate at lo
  push_cast at lo
  linarith only [lo,mul_le_mul_of_nonneg_left t₂ (sq_nonneg (h:ℝ))]

lemma Window.npos (w : Window K h R j n t) : 0 < n := by have := w.scale.total; omega

lemma Window.layers_lower (w : Window K h R j n t) : 2^layers t ≤ t := by
  have := (layer_bounds w.size.time).1
  omega

lemma Window.deficit (w : Window K h R j n t)
    (gap : ((totalCost n-r:ℕ):ℝ)*T n ≤ K*(n:ℝ)^2) :
    (totalCost n-r)*(8*h^2*t) ≤ K*n^2 := by
  have := (mul_le_mul_of_nonneg_left w.low (Nat.cast_nonneg (α := ℝ) (totalCost n-r))).trans gap
  exact_mod_cast this

lemma Window.quota (w : Window K h R j n t)
    (gap : ((totalCost n-r:ℕ):ℝ)*T n ≤ K*(n:ℝ)^2) :
    totalCost n-r ≤ K*first n h*allowance n h t := by
  have ph := w.scale.ph
  have pt := w.scale.cycle
  have small := multiplicity h w.scale.total.le ph
  have many := multiplicity _ w.scale.large w.scale.positive
  have all : n^2 ≤ 2*h*first n h*(2*steps h t*Scale.size n h t) := by
    rw [sq]
    exact Nat.mul_le_mul small many
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 8*h^2*t by positivity)
  refine (w.deficit gap).trans ((Nat.mul_le_mul_left K all).trans ?_)
  unfold allowance steps rate
  linarith only [Nat.zero_le (K*h^3*first n h*t*Scale.size n h t)]

lemma Parameters.time_budget (par : Parameters K h R j γ C₀ C η)
    (w : Window K h R j n t)
    (gap : ((totalCost n-r:ℕ):ℝ)*T n ≤ K*(n:ℝ)^2) :
    (totalCost n-r)*t ≤ n^2 := by
  have ph := w.scale.ph
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 8*h^2 by positivity)
  rw [mul_left_comm (8*h^2)]
  exact (w.deficit gap).trans (Nat.mul_le_mul_right _
    (par.capacity.trans (by nlinarith)))

end
end MultiplicationBudget.DiffuseObstruction
