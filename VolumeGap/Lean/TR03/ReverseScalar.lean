module

public import TR03.Shift
public import TR03.Merging
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A generalized uniform-shift comparison. The slack g is the number of
core entries in excess of the denominator degree. -/
@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TR03.Reverse
open Finset
variable {ι : Type*} {l : ι → ℝ} {g j r : ℕ} {s t : Finset ι}

theorem binom (hg : 0 < g) (hj : j ≤ 2*g) :
    (Nat.multichoose (g+1) j : ℝ) ≤ (3:ℝ) * Nat.multichoose g j := by
  have h : g+j-1+1=g+j := by omega
  have he := Nat.choose_mul_succ_eq (g+j-1) j
  rw [h,show g+j-j = g by omega] at he
  have he' : ((g+j-1).choose j : ℝ) * ((g:ℝ)+j) = ((g+j).choose j : ℝ) * g := by
    exact_mod_cast he
  rw [Nat.multichoose_eq,Nat.multichoose_eq,show g+1+j-1=g+j by omega]
  have hj' : (g:ℝ)+j ≤ 3*g := by exact_mod_cast (show g+j≤3*g by omega)
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hg : (0:ℝ)<g)
  rw [← he']
  linarith only [mul_le_mul_of_nonneg_left hj' (Nat.cast_nonneg (α := ℝ) ((g+j-1).choose j))]

theorem top_shift {a : ℝ} (hl : Positive l) (ha : 0 ≤ a) (hg : 0 < g)
    (hr : r ≤ 2*g) (s : Finset ι) :
    Shift.coeff s l a (g+1) r ≤ (3:ℝ)*Shift.coeff s l a g r := by
  rw [Shift.coeff,Shift.coeff,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mem_range] at hi
  rw [mul_left_comm (3:ℝ),← mul_assoc (3:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (binom hg (by omega : i ≤ 2*g)) (pow_nonneg ha i))
    (elem_nonneg (fun i _ => (hl i).le) _)

theorem rho_slack [DecidableEq ι] {a : ℝ} (hl : Positive l) (hr : 0 < r)
    (hg : 0 < g) (hw : r ≤ 2*g) (hs : s.card + 1 = g+r) (hst : Disjoint s t)
    (ha : 0 ≤ a) (hm : ∑ i ∈ t, l i ≤ (g:ℝ)*a) :
    rho (s∪t) (r-1) l ≤ (3:ℝ)*rho s (r-1) (fun i => l i+a) := by
  have hp : Positive (fun i => l i+a) := fun i => add_pos_of_pos_of_nonneg (hl i) ha
  have hcard : r-1 ≤ s.card := by omega
  have hu : r-1 ≤ (s∪t).card := hcard.trans (card_le_card subset_union_left)
  rw [rho,rho,← mul_div_assoc,div_le_div_iff₀ (elem_pos hl hu) (elem_pos hp hcard),
    show r-1+1=r by omega]
  have h := Shift.coeff_order s t hst hl ha hm (r-1) r (by omega)
  have ht := top_shift hl ha hg hw s
  rw [Shift.at_degree s l a (g+1) (r-1) (by omega)] at h
  rw [Shift.at_degree s l a g r (by omega)] at ht
  exact h.trans (mul_le_mul_of_nonneg_right ht (elem_pos hl hu).le)

end TR03.Reverse
