module

public import StructureCompetition.BinaryForms.FrequencyPhase

/-! The quarter-frequency gap follows by subtracting an explicit quadratic from the loss. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {b : ℝ} {d k : ℕ}

theorem phase_gap (hd : 0<d) (he : b=relativeMode d k) (hb : b∈Ioo (0:ℝ) 1) :
    9*d*b^2/32≤frequencyPhase d k b-frequencyPhase d k (b/4) := by
  let f (s : ℝ) := frequencyPhase d k s+d*(b-s)^2/2
  let g (s : ℝ) := d*(b-s)/(1-s^2)-d*(b-s)
  have hder (s) (hs : s∈Icc (b/4) b) : HasDerivAt f (g s) s := by
    have hs' : s∈Ico (0:ℝ) 1 := ⟨by linarith only [hb.1,hs.1],hs.2.trans_lt hb.2⟩
    have hv := ((((hasDerivAt_id' s).const_sub b).fun_pow 2).const_mul (d:ℝ)).div_const 2
    convert (phase_derivative hd he hs').add hv using 1
    unfold g
    norm_num
    ring
  have hp : b/4<b := by linarith only [hb.1]
  obtain ⟨s,hs,eq⟩ := exists_hasDerivAt_eq_slope f g hp
    (fun _ h => (hder _ h).continuousAt.continuousWithinAt)
    (fun _ h => hder _ (Ioo_subset_Icc_self h))
  have hv : 0≤g s := by
    have hs' : 0<s := by linarith only [hs.1,hb.1]
    have hu : s<1 := hs.2.trans hb.2
    have hn := sub_pos.mpr (pow_lt_one₀ hs'.le hu (by decide : 2≠0))
    unfold g
    rw [sub_nonneg,le_div_iff₀ hn]
    exact mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hs.2.le))
      (sub_le_self _ (sq_nonneg _))
  rw [eq,le_div_iff₀ (sub_pos.mpr hp),zero_mul] at hv
  unfold f at hv
  linarith only [hv]

theorem quarter_mode (hb : b∈Ioo (0:ℝ) 1) : b/4∈Ioo (0:ℝ) 1 :=
  ⟨by linarith only [hb.1],by linarith only [hb.2]⟩

theorem tilt_positive {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) : 0<tiltRadius s := by
  have hp := hs.1
  exact div_pos (sub_pos.mpr hs.2) (by positivity)

end
end StructureCompetition.BinaryForms
