module

public import LogRank.FacetFlowToll

/-! The decrease in log pressure pays for the inverse cost of one adjustment. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FacetFlow

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {I J H L Z Y : Type} [Fintype I] [Fintype J] [Fintype H] [Fintype L] [Fintype Z]
    {U V T : Finset Y} {k s a m : ℝ}


variable {u A B t : ℝ}

theorem log_pay (hk : 100 ≤ k) (hA : 0 < A) (hB : 0 < B)
    (h : A * (u/2) ≤ 8*k*(A-B)) :
    u / (16*k) ≤ log A - log B := by
  have hp : 0 < k := by linarith
  have he := Real.log_le_sub_one_of_pos (div_pos hB hA)
  rw [Real.log_div hB.ne' hA.ne'] at he
  have hh : u / (16*k) ≤ 1 - B/A := by
    field_simp
    linarith only [h]
  linarith only [hh,he]

theorem log_room (hk : 100 ≤ k) (hu : 1 / k^12000 < u) (hu' : u ≤ 1)
    (h : u / (16*k) ≤ t) :
    1 / k^12002 ≤ t ∧ 5*u/k^4 ≤ 1 ∧ 5*u/k^4 ≤ t/k^2 := by
  have hp : 0 < k := by linarith
  have hpos : 0 < u := lt_of_lt_of_le (by positivity) hu.le
  refine ⟨le_trans ?_ h,?_,le_trans ?_ (div_le_div_of_nonneg_right h (sq_nonneg k))⟩
  · apply le_trans _ (div_le_div_of_nonneg_right hu.le (by positivity : 0 ≤ 16*k))
    rw [show (12002:ℕ) = 12000 + 2 by decide,pow_add]
    field_simp
    linarith
  · rw [div_le_iff₀ (by positivity),one_mul]
    exact le_trans (show 5*u ≤ k by linarith) (le_self_pow₀ (by linarith) (by decide))
  · field_simp
    nlinarith only [hpos,hk]

end LogRank.FacetFlow
