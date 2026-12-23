module

public import StructureCompetition.BinaryForms.TiltBand

/-! Logarithmic spectral bounds for each interior relative mode and both ends of its interpolation chord. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d k : ℕ} {A : ℕ → ℂ} {P : ℝ[X]} {S : Finset ℝ} {s b t : ℝ} {z : ℂ}

theorem Dominant.log_band_upper (g : Dominant d A k) (ha : FourierData d P A)
    (h : CriticalFrame d P b S) (hd : 0<d) (hb : Balanced d P)
    (hs : s∈Ioo (0:ℝ) 1) (hu : s≤relativeMode d k) (hz : ‖z‖=1) :
    tiltedLog d (criticalModes d A) z s≤frequencyPhase d k s+2*log (d+1) := by
  have hp := tilt_positive hs
  have hn : ‖radiusPoint z (tiltRadius s)‖≠1 := by
    rw [radius_norm _ hz hp]
    exact (tilt_radius (show s∈Ioc (0:ℝ) 1 from ⟨hs.1,hs.2.le⟩)).2.ne
  have hh := Real.log_le_log (norm_pos_iff.mpr (h.criticalModes_ne hd ha hn))
    (g.band_upper ha hd hb hs hu hz)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at hh
  push_cast at hh
  unfold tiltedLog frequencyPhase
  linarith only [hh]

theorem Dominant.log_band_lower (g : Dominant d A k) (ha : FourierData d P A)
    (hd : 0<d) (hb : Balanced d P) (hs : s∈Ioo (0:ℝ) 1)
    (hp : 0<relativeMode d k) :
    ∃ z : ℂ, ‖z‖=1 ∧ frequencyPhase d k s+log (relativeMode d k)-log 2-log (d+1)≤
      tiltedLog d (criticalModes d A) z s := by
  obtain ⟨z,hz,he⟩ := g.band_lower ha hd hb hs hp
  have hv := tilt_positive hs
  have hh := Real.log_le_log (by positivity) he
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_div hp.ne' (by positivity),
    Real.log_mul (by norm_num) (by positivity)] at hh
  refine ⟨z,hz,?_⟩
  unfold tiltedLog frequencyPhase
  linarith only [hh]

theorem Dominant.log_band_end (g : Dominant d A k) (ha : FourierData d P A)
    (h : CriticalFrame d P b S) (hd : 0<d) (hb : Balanced d P)
    (he : t=relativeMode d k) (ht : t∈Ioo (0:ℝ) 1) (z : ℂ) :
    tiltedLog d (criticalModes d A) z 1≤frequencyPhase d k t+2*log (d+1) := by
  rw [phase_at_frequency hd he ht,he]
  exact (h.endpoint hd ha hb z).trans (g.log_energy ha hd hb)

end
end StructureCompetition.BinaryForms
