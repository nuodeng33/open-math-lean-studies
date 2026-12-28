module

public import StructureCompetition.BinaryForms.CubicAxis

/-! A feasible cubic arc through an arbitrary signed orthogonal pair, with exact energy gain. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {s t a b r : ℝ} {P U : ℝ[X]}

def cubicPath (P U : ℝ[X]) (r : ℝ) := r • P + ((r-r^3)/2) • U

theorem cubic_start (P U : ℝ[X]) : cubicPath P U 1=P := by simp [cubicPath]

theorem cubic_form (hp : Form 3 P) (hu : Form 3 U) (r : ℝ) :
    Form 3 (cubicPath P U r) := (hp.scale _).add (hu.scale _)

theorem cubic_safe {z : ℝ} (hz : |z|≤2) : |(3*z-z^3)/2|≤1 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  exact abs_le.mpr ⟨by linarith only [mul_nonneg (sq_nonneg (z+1)) (sub_nonneg.mpr hu)],
    by linarith only [mul_nonneg (sq_nonneg (z-1)) (sub_nonneg.mpr hl)]⟩

theorem cubic_feasible (ho : cos (s-t)=0) (ha : |a|=1) (hb : |b|=1)
    (hr : r^2≤2) : Feasible 3 (cubicPath (twoAxes 3 s t a b) (bisector s t a b) r) := by
  refine (spectral_le_iff _ _ _).mpr (fun x => ?_)
  rw [cubicPath,trace_add,trace_scale,trace_scale,cubic_axis_value ho ha hb,
    bisector_value,show (r*((3*along s t a b x-along s t a b x^3)/2) +
      (r-r^3)/2*along s t a b x^3) = (3*(r*along s t a b x)-(r*along s t a b x)^3)/2 by ring]
  apply cubic_safe
  apply abs_le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,sq (2:ℝ)]
  exact mul_le_mul hr (along_bound ho ha hb x) (sq_nonneg _) (by norm_num)

theorem cubic_energy (ho : cos (s-t)=0) (ha : |a|=1) (hb : |b|=1) (r : ℝ) :
    energy 3 (cubicPath (twoAxes 3 s t a b) (bisector s t a b) r)=2+2*(r^2-1)^3 := by
  rw [cubicPath,energy_step,energy_scale,pair_scale,two_energy ho ha hb (by decide),
    bisector_pair ho ha hb,bisector_energy ho ha hb]
  ring

theorem cubic_distance (ho : cos (s-t)=0) (ha : |a|=1) (hb : |b|=1) (r : ℝ) :
    energy 3 (cubicPath (twoAxes 3 s t a b) (bisector s t a b) r - twoAxes 3 s t a b) =
      2*(r-1)^2 * (r^4+2*r^3-r+1) := by
  have he (P U : ℝ[X]) : cubicPath P U r-P=(r-1) • P + ((r-r^3)/2) • U := by
    rw [cubicPath,sub_smul,one_smul,sub_add_eq_add_sub]
  rw [he,energy_step,energy_scale,pair_scale,two_energy ho ha hb (by decide),
    bisector_pair ho ha hb,bisector_energy ho ha hb]
  ring

end
end StructureCompetition.BinaryForms
