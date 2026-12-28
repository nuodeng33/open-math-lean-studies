module

public import CostFlatness.Young

@[expose] public section
namespace MultiplicationBudget.CostFlatness
open ReverseBounds StableProfiles Finset MeasureTheory Filter
noncomputable section

def budget (P : Sample) (e : ℝ → ℝ) :=
  P.costSum + 2*P.N - (∫ t, P.field t^2) + (∫ t, e t^2)

def tol (P : Sample) (K u : ℝ) := u*(P.N*K)

/-- A nonnegative L² majorant of the error, required only where
the field is nonzero. The original measurable-set version follows
by taking the restricted absolute error. -/
structure Flat (P : Sample) (K u : ℝ) (e : ℝ → ℝ) : Prop where
  scale : 1 ≤ K
  positive : 0 < u
  small : u ≤ 1
  nonneg : ∀ t, 0 ≤ e t
  measurable : AEStronglyMeasurable e volume
  square : Integrable (fun t => e t^2)
  cover : ∀ᵐ t ∂volume, P.field t = 0 ∨ |P.field t-K| ≤ e t
  bound : budget P e ≤ u^2*(P.N*K)

variable {P : Sample} {K u : ℝ} {e : ℝ → ℝ}

lemma n_nonneg (P : Sample) : 0 ≤ P.N := Nat.cast_nonneg _

lemma fund (P : Sample) (e : ℝ → ℝ) :
    P.slackSum + P.N + (∫ t, e t^2) ≤ budget P e := by
  unfold budget
  linarith only [P.budget]

lemma energy_pos (e : ℝ → ℝ) : 0 ≤ ∫ t, e t^2 := integral_nonneg fun _ => sq_nonneg _

namespace Flat

variable (h : Flat P K u e)
include h

lemma scale_pos : 0 < K := zero_lt_one.trans_le h.scale
lemma room : 0 ≤ P.N*K := mul_nonneg (n_nonneg P) h.scale_pos.le
lemma tolerance : 0 ≤ tol P K u := mul_nonneg h.positive.le h.room

lemma budget_le : budget P e ≤ tol P K u := by
  apply h.bound.trans
  exact mul_le_mul_of_nonneg_right (sq_le h.positive.le h.small) h.room

lemma count : P.N ≤ tol P K u := by
  linarith only [P.slackSum_nonneg,energy_pos e,fund P e,h.budget_le]

lemma reserve : P.slackSum ≤ tol P K u := by
  linarith only [n_nonneg P,energy_pos e,fund P e,h.budget_le]

lemma error_bound : (∫ t, e t^2) ≤ u^2*(P.N*K) := by
  linarith only [n_nonneg P,P.slackSum_nonneg,fund P e,h.bound]

lemma rims_bound : (∫ t, P.rims t^2) ≤ u^2*(P.N*K) := by
  linarith only [P.rim_budget,energy_pos e,fund P e,h.bound]

lemma upper : ∀ᵐ t ∂volume, P.field t ≤ K + e t := by
  filter_upwards [h.cover] with t ht
  rcases ht with z|p
  · rw [z]
    exact add_nonneg h.scale_pos.le (h.nonneg t)
  linarith only [(abs_le.mp p).2]

lemma control : (∫ t, P.field t^2) ≤ 3*(P.N*K) := by
  have eq : (∫ t, P.field t^2) ≤ ∫ t, e t^2 + (2*K)*P.field t := by
    apply integral_mono_ae P.field_sq (h.square.add (P.total_integral.const_mul _))
    filter_upwards [h.cover] with t ht
    change P.field t^2 ≤ e t^2 + 2*K*P.field t
    rcases ht with z|p
    · rw [z,mul_zero,add_zero];norm_num; exact sq_nonneg _
    have cmp := pow_le_pow_left₀ (abs_nonneg _) p 2
    rw [sq_abs] at cmp
    linarith only [cmp,sq_nonneg K]
  rw [integral_add h.square (P.total_integral.const_mul _),integral_const_mul,P.mass] at eq
  have fee := h.error_bound.trans (mul_le_of_le_one_left h.room
    (pow_le_one₀ h.positive.le h.small))
  linarith only [eq,fee]

end Flat

end
end MultiplicationBudget.CostFlatness
