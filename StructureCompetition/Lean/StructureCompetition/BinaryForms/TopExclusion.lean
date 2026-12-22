module

public import StructureCompetition.BinaryForms.CosineThreshold

/-! The independent top-mode obstruction for all one-inactive-direction candidates of degree at least six. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {a b : ℝ}

theorem harmonic_amplitude (hd : 3≤d) (h : Harmonic d P) : topAmplitude d P=1 := by
  obtain ⟨a,rfl⟩ := h
  have ht := top_control (wave_form d a) (wave_feasible _ _) hd
  apply le_antisymm ht.1
  have hv := Complex.re_le_norm (cis a * Polynomial.aeval Complex.I (wave d a))
  rw [←wave_eval (wave_form d a) a,←show energy d (wave d a)=pair d (wave d a) (wave d a) from rfl,
    wave_energy (by omega : 0<d),norm_mul,circle_norm,one_mul] at hv
  rw [topAmplitude,le_div_iff₀ (by positivity),one_mul]
  exact hv

theorem cost_gap (hd : 6≤d) : 1/((d:ℝ)-3+2/d)<27/64 := by
  have hh : (6:ℝ)≤d := by exact_mod_cast hd
  have hp : 0<(d:ℝ)-3+2/d := by linarith [show (0:ℝ)<2/d by positivity]
  rw [div_lt_div_iff₀ hp (by norm_num)]
  linarith only [hh,show (0:ℝ)<2/d by positivity]

theorem cheb_unbalanced (hd : 6≤d) (ha : |a|=1) (hb : cos (π/d)<b) (hu : b<1) (s : ℝ) :
    ¬Balanced d (a • cheb d b s) := by
  have hk : 3≤d := by omega
  have hp := cos_step_pos hk
  have he := cheb_amplitude (by omega : 0<d) ha (hp.trans hb).le s
  have hn : ¬Harmonic d (a • cheb d b s) := by
    intro h
    have hh := pow_lt_one₀ (hp.trans hb).le hu (by omega : d≠0)
    exact hh.ne (he.symm.trans (harmonic_amplitude hk h))
  intro h
  have hl := h.top_bound hk hn
  rw [he] at hl
  have hv := ((cost_gap hd).trans_le (six_cosine hd)).trans
    (pow_lt_pow_left₀ hb hp.le (by omega : d≠0))
  exact hv.not_ge hl

theorem high_single_exclusion (hd : 6≤d) (hp : Form d P) (hf : Feasible d P)
    (hn : Nonconstant d P) (hg : (critical d P).ncard=d) (hc : (contacts d P).ncard+1=d) :
    ¬Balanced d P := by
  obtain ⟨s,_,_,a,b,ha,hb,hu,rfl⟩ := one_inactive_normal (by omega : 3≤d) hp hf hn hg hc
  exact cheb_unbalanced hd ha hb hu s

end
end StructureCompetition.BinaryForms
