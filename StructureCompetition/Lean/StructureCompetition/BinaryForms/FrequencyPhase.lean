module

public import StructureCompetition.BinaryForms.CriticalChord

/-! The tilted monomial matches the entropy gap at the relative frequency and has explicit slope. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {s b : ℝ} {d k : ℕ}

def frequencyPhase (d k : ℕ) (s : ℝ) := d*log (1+s)+k*log (tiltRadius s)

theorem phase_formula (d k : ℕ) (hs : s∈Ico (0:ℝ) 1) :
    frequencyPhase d k s=((d:ℝ)-k)*log (1+s)+k*log (1-s) := by
  have hp := hs.1
  rw [frequencyPhase,tiltRadius,Real.log_div (sub_pos.mpr hs.2).ne' (by positivity)]
  ring

theorem relative_scale (d k : ℕ) (hd : 0<d) (hb : b=relativeMode d k) :
    d*(1-b)=2*(k:ℝ) := by
  rw [hb,relative_mode_eq hd]
  field_simp
  ring

theorem phase_at_frequency (hd : 0<d) (he : b=relativeMode d k) (hb : b∈Ioo (0:ℝ) 1) :
    frequencyPhase d k b=d*entropyGap b := by
  have hh := relative_scale d k hd he
  have hp := hb.1
  rw [phase_formula d k ⟨hp.le,hb.2⟩,entropyGap,entropy_expand,
    show (1:ℝ)-(1-b)/2=(1+b)/2 by ring,
    Real.log_div (sub_pos.mpr hb.2).ne' (by norm_num),Real.log_div (by positivity) (by norm_num)]
  linear_combination (log (1+b)-log (1-b))/2*hh

theorem phase_derivative (hd : 0<d) (he : b=relativeMode d k) (hs : s∈Ico (0:ℝ) 1) :
    HasDerivAt (frequencyPhase d k) (d*(b-s)/(1-s^2)) s := by
  have hh := relative_scale d k hd he
  have hp := hs.1
  have hl := sub_pos.mpr hs.2
  have hf := ((hasDerivAt_id' s).const_add 1).log (by positivity)
  have hg := ((hasDerivAt_id' s).const_sub 1).log hl.ne'
  have ht := (hf.const_mul ((d:ℝ)-k)).add (hg.const_mul (k:ℝ))
  convert ht.congr_of_eventuallyEq (f₁ := frequencyPhase d k) (by
    filter_upwards [Ioo_mem_nhds (by linarith : (-1:ℝ)<s) hs.2] with t ht
    simp only [frequencyPhase,tiltRadius,Real.log_div (sub_pos.mpr ht.2).ne'
      (show 1+t≠0 by linarith only [ht.1]),Pi.add_apply]
    ring) using 1
  rw [show 1-s^2=(1-s)*(1+s) by ring]
  field_simp
  linarith only [hh]

end
end StructureCompetition.BinaryForms
