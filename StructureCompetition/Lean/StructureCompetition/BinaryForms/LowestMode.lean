module

public import StructureCompetition.BinaryForms.AxisRates

/-! The lowest admissible cosine agrees at every active line. Moving toward it improves every genuinely mixed grid. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d k : ℕ} {s : ℝ}

def paddedWave (d k : ℕ) (s : ℝ) := wave k (-(k:ℝ)*s) * radial ((d-k)/2)

theorem padded_form (hk : k≤d) (he : Even (d-k)) (s : ℝ) :
    Form d (paddedWave d k s) := by
  have hv := (wave_form k (-(k:ℝ)*s)).mul (radial_form ((d-k)/2))
  rw [Nat.even_iff] at he
  rwa [show k+2*((d-k)/2)=d by omega] at hv

theorem padded_trace (hk : k≤d) (he : Even (d-k)) (s t : ℝ) :
    traceForm d (paddedWave d k s) t=cos (k*(t-s)) := by
  have hv := trace_mul (wave_form k (-(k:ℝ)*s)) (radial_form ((d-k)/2)) t
  rw [Nat.even_iff] at he
  rw [show k+2*((d-k)/2)=d by omega,wave_trace,radial_trace,mul_one] at hv
  exact hv.trans (by congr 1;ring)

theorem even_grid_gain (h : Admissible d k 1) (s : ℝ) :
    EnergyGain d (regular d k 1 s) 2 := by
  have he : Even d := h.2.elim (fun hh => hh.2.1) (fun hh => by norm_num at hh)
  obtain ⟨i,hi,hv⟩ := mode_zero (k := k) he
  obtain ⟨n,hn⟩ := he
  rw [←two_mul] at hn
  subst d
  apply competitor_gain (regular_balanced h s) (radial_form n) (radial_spectral n).le
  · intro eq
    obtain ⟨x,y,hxy⟩ := regular_nonconstant h s
    exact hxy (by rw [eq,radial_trace,radial_trace])
  intro t ht
  have hh := active_modes h ht.2 hi
  rw [radial_trace]
  rwa [hv,zero_mul,cos_zero] at hh

theorem Admissible.alternating (h : Admissible d k (-1)) : k≤d ∧ Even (d-k) :=
  h.2.elim (fun hh => by norm_num at hh) (fun hh => hh.2)

theorem mixed_grid_gain (h : Admissible d k (-1))
    (hn : regular d k (-1) s≠paddedWave d k s) : EnergyGain d (regular d k (-1) s) 2 := by
  obtain ⟨hk,he⟩ := h.alternating
  have hf : Feasible d (paddedWave d k s) := by
    refine (spectral_le_iff _ _ _).mpr (fun t => ?_)
    rw [padded_trace hk he]
    exact abs_cos_le_one _
  apply competitor_gain (regular_balanced h s) (padded_form hk he s) hf hn
  intro t ht
  obtain ⟨j,hj,hv⟩ := mode_basic h.grid_pos hk he
  rw [padded_trace hk he,←hv]
  exact active_modes h ht.2 hj

end
end StructureCompetition.BinaryForms
