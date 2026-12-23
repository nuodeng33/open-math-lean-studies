module

public import StructureCompetition.BinaryForms.LogThresholds

/-! Exclude the leading-frequency end of the dominant spectrum and identify the entropy estimate in both directions. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d k : ℕ} {P : ℝ[X]} {A : ℕ → ℂ} {S : Finset ℝ} {b : ℝ}

def relativeMode (d k : ℕ) := mode d k/d

theorem relative_mode_eq (hd : 0<d) (k : ℕ) :
    relativeMode d k=1-2*(k/d:ℝ) := by
  rw [relativeMode,mode]
  field_simp

theorem Dominant.fraction (h : Dominant d A k) (hd : 0<d) :
    (k/d:ℝ)∈Icc (0:ℝ) 2⁻¹ := by
  have hv : 2*(k:ℝ)≤d := by exact_mod_cast h.half
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith only [hv])⟩

theorem Dominant.relative (h : Dominant d A k) (hd : 0<d) :
    relativeMode d k∈Icc (0:ℝ) 1 := by
  obtain ⟨hl,hu⟩ := h.fraction hd
  rw [relative_mode_eq hd]
  exact ⟨by linarith only [hu],by linarith only [hl]⟩

theorem Dominant.log_window (g : Dominant d A k) (h : FourierData d P A) (hd : 0<d)
    (hb : Balanced d P) :
    logLoss d P-log (d+1)≤log (d.choose k) ∧
    log (d.choose k)≤logLoss d P+log 2+log (d+1) := by
  obtain ⟨h₁,h₂⟩ := g.weight_window h hd hb
  have hc : 0<(d.choose k:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by have := g.half;omega))
  have he := relative_positive hb
  have hl := Real.log_le_log (by positivity) h₁
  have hu := Real.log_le_log (by positivity) h₂
  rw [Real.log_mul he.ne' hc.ne',one_div,Real.log_inv] at hl
  rw [Real.log_mul he.ne' hc.ne',Real.log_mul (by norm_num) (by positivity)] at hu
  unfold logLoss
  exact ⟨by linarith only [hl],by linarith only [hu]⟩

theorem Dominant.entropy_window (g : Dominant d A k) (h : FourierData d P A)
    (hd : 0<d) (hb : Balanced d P) :
    logLoss d P-log (d+1)≤d*binEntropy (k/d) ∧
    d*binEntropy (k/d)≤logLoss d P+log 2+2*log (d+1) := by
  obtain ⟨hl,hu⟩ := g.log_window h hd hb
  obtain ⟨h₁,h₂⟩ := log_entropy_window hd (show k≤d by have := g.half;omega)
  exact ⟨hl.trans h₂,by linarith only [h₁,hu]⟩

theorem Dominant.high_excluded (g : Dominant d A k) (h : FourierData d P A)
    (hf : CriticalFrame d P b S) (hd : 10^6≤d) (hb : Balanced d P) (hn : ¬Harmonic d P) :
    49*d/1000<log (d.choose k) ∧ relativeMode d k<99/100 := by
  have hd' : 0<d := by omega
  have he := (g.log_window h hd' hb).1
  have hc : 49*d/1000<log (d.choose k) := by
    linarith only [he,hf.exponential_loss hd hb hn,log_successor_small hd,
      (Nat.cast_pos.mpr hd' : 0<(d:ℝ))]
  refine ⟨hc,?_⟩
  by_contra! hh
  rw [relative_mode_eq hd'] at hh
  have hv := Real.binEntropy_strictMonoOn.monotoneOn (g.fraction hd')
    (show (1/200:ℝ)∈Icc (0:ℝ) 2⁻¹ by constructor <;> norm_num) (by linarith only [hh])
  have ht := mul_lt_mul_of_pos_left (hv.trans_lt small_entropy)
    (Nat.cast_pos.mpr hd' : 0<(d:ℝ))
  have hg := (log_entropy_window hd' (show k≤d by have := g.half;omega)).2
  linarith only [hc,hg,ht,(Nat.cast_pos.mpr hd' : 0<(d:ℝ))]

end
end StructureCompetition.BinaryForms
