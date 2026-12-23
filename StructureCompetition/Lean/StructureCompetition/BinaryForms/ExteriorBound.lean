module

public import StructureCompetition.BinaryForms.TangentLimit

/-! The finite two-sided logarithmic restriction for every balanced nonharmonic frame, via the exterior inverse in reciprocal coordinates. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d m : ℕ} {P : ℝ[X]} {S : Finset ℝ} {b a : ℝ}

def exteriorCap (d r : ℕ) := (π*r/2)*tan (π*r/(2*d))

theorem tangent_to_exterior (hm : 0<m) (hl : m<d)
    (he : tan (m*step (2*d)) * (-Real.log a/d) ≤ step (2*d)*(d-(m:ℝ))) :
    -Real.log a≤exteriorCap d (d-m) := by
  have hd := hm.trans hl
  have hv := step_positive (show 0<2*d by omega)
  let t := ((d:ℝ)-m)*step (2*d)
  have hh : 0<(d:ℝ)-m := sub_pos.mpr (Nat.cast_lt.mpr hl)
  have hp : 0<t := mul_pos hh hv
  have hs : (m:ℝ)*step (2*d)=π/2-t := by
    unfold t
    linarith only [half_turn hd]
  have ht : 0<tan t :=
    tan_pos_of_pos_of_lt_pi_div_two hp (by
      linarith only [hs,mul_pos (Nat.cast_pos.mpr hm : 0<(m:ℝ)) hv])
  rw [hs,tan_pi_div_two_sub,inv_mul_le_iff₀ ht,div_le_iff₀ (by positivity)] at he
  have hu : π*((d-m:ℕ):ℝ)/(2*d)=t := by
    rw [Nat.cast_sub hl.le]
    unfold t step
    push_cast
    ring
  rw [exteriorCap,hu,Nat.cast_sub hl.le]
  apply he.trans
  exact le_of_eq (by linear_combination ((d:ℝ)-m)*tan t*(half_turn hd))

theorem CriticalFrame.exterior_upper (h : CriticalFrame d P b S)
    (hm : 0<(fullArcs d P b S).card) (hl : (fullArcs d P b S).card<d) :
    -Real.log (topAmplitude d P)≤exteriorCap d (d-(fullArcs d P b S).card) := by
  have hd := hm.trans hl
  obtain ⟨A,ha⟩ := fourier_data hd h.form
  obtain ⟨B,hb⟩ := (h.disk_data hd ha).closed_branch
  have he := h.tangent_total ha hb hm hl
  rw [hb.potential_zero,ha.disk_center] at he
  exact tangent_to_exterior hm hl he

theorem CriticalFrame.exterior_bound (h : CriticalFrame d P b S)
    (hd : 3≤d) (hb : Balanced d P) (hn : ¬Harmonic d P)
    (hm : 0<(fullArcs d P b S).card) (hl : (fullArcs d P b S).card<d) :
    Real.log ((d:ℝ)-3+2/d)≤ -Real.log (topAmplitude d P) ∧
    -Real.log (topAmplitude d P)≤exteriorCap d (d-(fullArcs d P b S).card) := by
  refine ⟨?_,h.exterior_upper hm hl⟩
  have he := Real.log_le_log h.top_positive (hb.top_bound hd hn)
  rw [one_div,Real.log_inv] at he
  exact le_neg.mpr he

end
end StructureCompetition.BinaryForms
