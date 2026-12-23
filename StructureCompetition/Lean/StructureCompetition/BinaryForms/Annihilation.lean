module

public import StructureCompetition.BinaryForms.PlaneTests

/-! Suppress the entire signed contact sum by killing the exceptional directions and bounding the remaining projections. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {S J : Finset ℝ} {P : ℝ[X]} {b t : ℝ}

def meshWidth (d : ℕ) : ℝ := 1/(2*d)

theorem mesh_pos (hd : 0<d) : 0<meshWidth d := by unfold meshWidth;positivity

theorem displacement {m : ℕ} (hm : 280*m<d) :
    2*m*meshWidth d≤1/280 := by
  have hd : 0<d := by omega
  have hh : 280*(m:ℝ)<d := by exact_mod_cast hm
  rw [meshWidth,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [hh]

theorem small_projection (d : ℕ) {x : ℝ} (hx : |cos (t+π/4-x)|≤924/1000)
    {z : ℂ} (hz : ‖z-cis (t+π/4)‖≤1/280) : |coordAt x z^d|≤(93/100:ℝ)^d := by
  have hh := (coordAt_bound x _).trans hz
  rw [coordAt_sub,coordAt_cis] at hh
  rw [abs_pow]
  apply pow_le_pow_left₀ (abs_nonneg _)
  linarith only [hh,hx,abs_sub_abs_le_abs_sub (coordAt x z) (cos (t+π/4-x))]

theorem CriticalFrame.test_contact (h : CriticalFrame d P b S) (ht : J=outsideAngles S t (π/8))
    (hm : 280*J.card<d) {x : ℝ} (hx : Active d P x) :
    |paired (shiftList (meshWidth d) J.toList) (fun w => coordAt x w^d) (cis (t+π/4))|≤
      (93/100:ℝ)^d := by
  have hd : 0<d := by omega
  by_cases he : chart b x∈J
  · rw [paired_kill d _ (Finset.mem_toList.mpr he),abs_zero]
    positivity
  have hg : chart b x∈S := (h.marks _).mpr ⟨chart_mem _ _,by
    rw [←abs_eq_zero,trace_chart,contact_stationary h.form h.unit.le hx,abs_zero]⟩
  rw [ht,outsideAngles,Finset.mem_filter,and_iff_right hg,not_le] at he
  have hv := vertical_cosine he
  rw [cosine_chart] at hv
  apply paired_le _ _ _ (shift_norm (mesh_pos hd) _)
  intro z hz
  rw [shift_length,Finset.length_toList] at hz
  exact small_projection d hv (hz.trans (displacement hm))

theorem CriticalFrame.test_output (h : CriticalFrame d P b S) (hb : Balanced d P)
    (ht : J=outsideAngles S t (π/8)) (hm : 280*J.card<d) :
    |paired (shiftList (meshWidth d) J.toList) (planeForm d P) (cis (t+π/4))|≤
      energy d P*(93/100:ℝ)^d := by
  obtain ⟨U,w,hu⟩ := hb
  rw [hu.mass,Finset.sum_mul]
  conv_lhs => arg 1; arg 2; rhs;rw [hu.repr]
  rw [plane_mixture,paired_finset]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro s hs
  rw [paired_scale,abs_mul,abs_mul,show |traceForm d P s|=1 from hu.sign _ hs,
    abs_of_pos (hu.pos _ hs),mul_one]
  exact mul_le_mul_of_nonneg_left (h.test_contact ht hm (hu.sign _ hs)) (hu.pos _ hs).le

end
end StructureCompetition.BinaryForms
