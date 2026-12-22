module

public import StructureCompetition.BinaryForms.EnergyGain

/-! A one-sided linear perturbation with a quadratic spectral bound, and the two-sided alternative. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P Q : ℝ[X]} {l : ℝ}

theorem gain_ray (hp : Form d P) (hq : Form d Q) (hn : Q≠0)
    (ha : 0≤pair d P Q) (he : l*energy d P<energy d Q)
    (hb : ∀ᶠ t in 𝓝[>] (0:ℝ), spectral d (P+t • Q)^2≤1+l*t^2) :
    EnergyGain d P 2 := by
  have hv := bombieri_pos hq hn
  let b := energy d Q-l*energy d P
  have hpos : 0<b := sub_pos.mpr he
  refine ⟨b/bombieri d Q^2,by positivity,?_⟩
  filter_upwards [(shrink_radius hv).eventually hb,self_mem_nhdsWithin] with δ hδ hd
  let t := δ/bombieri d Q
  have ht : 0<t := div_pos hd hv
  refine ⟨P+t • Q,hp.add (hq.scale _),?_,?_⟩
  · rw [add_sub_cancel_left,bombieri_scale,abs_of_pos ht]
    exact (div_mul_cancel₀ _ hv.ne').le
  have hi : b/bombieri d Q^2*δ^2=t^2*b := by unfold t;ring
  rw [hi,energy_step]
  unfold b
  linarith only [mul_le_mul_of_nonneg_right hδ (energy_nonneg d P),mul_nonneg ht.le ha,
    show δ/bombieri d Q=t from rfl]

theorem gain_segment (hp : Form d P) (hq : Form d Q) (hn : Q≠0)
    (he : l*energy d P<energy d Q)
    (hb : ∀ᶠ t in 𝓝 (0:ℝ), spectral d (P+t • Q)^2≤1+l*t^2) :
    EnergyGain d P 2 := by
  rcases le_total 0 (pair d P Q) with ha|ha
  · exact gain_ray hp hq hn ha he (hb.filter_mono nhdsWithin_le_nhds)
  have hc : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using (continuous_neg.tendsto (0:ℝ))
  apply gain_ray hp (hq.scale (-1)) (smul_ne_zero (by norm_num : (-1:ℝ)≠0) hn)
    (by rw [pair_scale_right,neg_one_mul];exact neg_nonneg.mpr ha)
    (by rw [neg_one_smul,energy_neg];exact he : l*energy d P<energy d ((-1:ℝ) • Q))
  filter_upwards [(hc.eventually hb).filter_mono nhdsWithin_le_nhds] with t ht
  rw [neg_sq] at ht
  rwa [neg_one_smul,smul_neg,←neg_smul]

theorem gain_feasible (hp : Form d P) (hq : Form d Q) (hn : Q≠0)
    (ha : 0≤pair d P Q) (hb : ∀ᶠ t in 𝓝[>] (0:ℝ), Feasible d (P+t • Q)) :
    EnergyGain d P 2 := by
  apply gain_ray hp hq hn ha (l := 0) (by rw [zero_mul];exact energy_pos hq hn)
  filter_upwards [hb] with t ht
  rw [zero_mul,add_zero]
  exact (pow_le_pow_left₀ (spectral_nonneg _ _) ht 2).trans_eq (one_pow _)

theorem gain_both (hp : Form d P) (hq : Form d Q) (hn : Q≠0)
    (hb : ∀ᶠ t in 𝓝 (0:ℝ), Feasible d (P+t • Q)) :
    EnergyGain d P 2 := by
  apply gain_segment hp hq hn (l := 0) (by rw [zero_mul];exact energy_pos hq hn)
  filter_upwards [hb] with t ht
  rw [zero_mul,add_zero]
  exact (pow_le_pow_left₀ (spectral_nonneg _ _) ht 2).trans_eq (one_pow _)

end
end StructureCompetition.BinaryForms
