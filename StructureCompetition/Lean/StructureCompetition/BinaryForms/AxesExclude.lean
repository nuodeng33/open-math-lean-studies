module

public import StructureCompetition.BinaryForms.Segment

/-! A two-sided improvement at two perpendicular powers in degree at least four. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {s t a b : ℝ}

theorem axis_ne (d : ℕ) (s : ℝ) : axis d s≠0 := spectral_unit_ne (axis_spectral _ _)

def crossTerm (d : ℕ) (s t : ℝ) := axis (d-2) s * axis 2 t

theorem cross_form (hd : 2≤d) (s t : ℝ) : Form d (crossTerm d s t) := by
  have he := (axis_form (d-2) s).mul (axis_form 2 t)
  rw [Nat.sub_add_cancel hd] at he
  exact he

theorem cross_ne (d : ℕ) (s t : ℝ) : crossTerm d s t≠0 :=
  mul_ne_zero (axis_ne _ _) (axis_ne _ _)

theorem cross_trace (hd : 2≤d) (s t x : ℝ) :
    traceForm d (crossTerm d s t) x = cos (x-s)^(d-2)*cos (x-t)^2 := by
  have he := trace_mul (axis_form (d-2) s) (axis_form 2 t) x
  rw [Nat.sub_add_cancel hd,axis_value,axis_value] at he
  exact he

theorem cross_feasible (hd : 4≤d) (ho : cos (s-t)=0) (ha : |a|=1) (hb : |b|=1)
    {z : ℝ} (hz : |z|≤2) : Feasible d (twoAxes d s t a b + z • crossTerm d s t) := by
  refine (spectral_le_iff _ _ _).mpr (fun x => ?_)
  rw [trace_add,trace_scale,cross_trace (by omega : 2≤d)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_pow,abs_pow]
  have he : |cos (x-s)|^4+|cos (x-t)|^4+2*(|cos (x-s)|^2*|cos (x-t)|^2)=1 := by
    linarith only [congrArg (fun u : ℝ => u^2) (axes_abs ho x)]
  refine le_trans ?_ he.le
  refine add_le_add ((axes_bound ha hb d s t x).trans
    (add_le_add (pow_le_pow_of_le_one (abs_nonneg _) (abs_cos_le_one _) hd)
      (pow_le_pow_of_le_one (abs_nonneg _) (abs_cos_le_one _) hd))) ?_
  exact mul_le_mul hz (mul_le_mul_of_nonneg_right
    (circle_power_le (by omega : 2≤d-2) _) (sq_nonneg _)) (by positivity) (by norm_num)

theorem two_not_maximal (hd : 4≤d) (ho : cos (s-t)=0) (ha : |a|=1) (hb : |b|=1) :
    ¬LocalMaximum d (twoAxes d s t a b) := by
  intro h
  apply h.no_segment (cross_form (by omega : 2≤d) s t) (cross_ne _ _ _)
  filter_upwards [abs_eventually_small] with z hz
  exact cross_feasible hd ho ha hb (hz.trans (by norm_num))

end
end StructureCompetition.BinaryForms
