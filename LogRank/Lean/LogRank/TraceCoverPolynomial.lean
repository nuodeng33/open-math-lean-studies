module

public import LogRank.TraceCoverMoment

/-! A positive kernel built from all inexpensive ordered words. Its rank uses Kraft lengths, with no dependence on the number of letters. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.TraceCover

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q n r k h d m u l g a : ℕ}
open Angle Real
variable [Fintype X] [Fintype Y] [Fintype Z]
variable {t b c : ℝ} {f : X → Y → Bool} {z : X → Z → ℝ}

def partialSum (w : Z → ℕ) (z : X → Z → ℝ) (t : ℝ) (d l : ℕ) :=
  ∑ k ∈ range l, select (light w d k) t z

variable {w : Z → ℕ}

theorem Kraft.rank (hw : Kraft w) (z : X → Z → ℝ) (t : ℝ) (d l : ℕ) :
    (partialSum w z t d l).rank ≤ l*2^d := by
  induction l with
  | zero => simp [partialSum]
  | succ l ih =>
    rw [partialSum,sum_range_succ,← sub_neg_eq_add,Nat.succ_mul]
    exact (rank_sub _ _).trans (Nat.add_le_add ih ((select_rank _ _ _).trans (hw.count _ _)))

theorem subexp (w : Z → ℕ) (z : X → Z → ℝ) (ht : 0 ≤ t) (d : ℕ) :
    ((base t z).map Real.exp - partialSum w z t d d).PosSemidef := by
  have h : (truncForm d (base t z) - partialSum w z t d d).PosSemidef := by
    rw [truncForm,partialSum,← sum_sub_distrib]
    exact posSemidef_sum _ fun _ _ => select_lower ht z _
  have hh := (trunc_diff (base_psd ht z) d).add h
  rwa [sub_add_sub_cancel] at hh

omit [Fintype X] in
theorem Kraft.tail (hw : Kraft w) (z : X → Z → ℝ) (ht : 0 ≤ t) (d : ℕ) (i : X) :
    d * (exp (t*(z i ⬝ᵥ z i)) - partialSum w z t d d i i) ≤
      t * energy w (z i) * exp (t*(z i ⬝ᵥ z i)) := by
  have hi := ((hasSum_nat_add_iff' d).mpr (exp_series (t*(z i ⬝ᵥ z i)))).mul_left (d:ℝ)
  have ho := (hasSum_nat_add_iff' d).mpr (series w (z i) t)
  have h₁ := hasSum_le (fun k => hw.late (z i) ht (Nat.le_add_left d k)) hi ho
  have h₂ := sum_le_sum (s := range d) (fun k _ => early (z := z) w i ht d k)
  rw [← Finset.mul_sum,sum_sub_distrib] at h₂
  rw [partialSum,Matrix.sum_apply]
  linarith only [h₁,h₂]

end LogRank.TraceCover
