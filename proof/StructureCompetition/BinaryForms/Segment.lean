module

public import StructureCompetition.BinaryForms.SmallSupport

/-! An improving feasible direction excludes local maximality. A two-sided segment only needs a nonzero direction. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P Q : ℝ[X]} {S : Finset ℝ} {w : ℝ → ℝ}

theorem LocalMaximum.no_ray (h : LocalMaximum d P) (hq : Form d Q) (hn : Q≠0)
    (hp : 0≤pair d P Q) (hf : ∀ᶠ t in 𝓝[>] (0:ℝ), Feasible d (P+t • Q)) : False := by
  have hv := h.scaled hq (show Form d 0 by simp [Form]) (r := fun _ => 1) (by fun_prop) rfl
    (by simpa only [trial,smul_zero,add_zero,Feasible] using hf)
  obtain ⟨t,ht,ht'⟩ := (hv.and
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t from self_mem_nhdsWithin)).exists
  rw [trial,smul_zero,add_zero,energy_step,one_pow,one_mul] at ht
  linarith only [ht,mul_nonneg ht'.le hp,mul_pos (sq_pos_of_pos ht') (energy_pos hq hn)]

theorem LocalMaximum.no_segment (h : LocalMaximum d P) (hq : Form d Q) (hn : Q≠0)
    (hf : ∀ᶠ t in 𝓝 (0:ℝ), Feasible d (P+t • Q)) : False := by
  rcases le_total 0 (pair d P Q) with hp|hp
  · exact h.no_ray hq hn hp (hf.filter_mono nhdsWithin_le_nhds)
  have hc : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using (continuous_neg.tendsto (0:ℝ))
  apply h.no_ray (hq.scale (-1)) (smul_ne_zero (by norm_num : (-1:ℝ)≠0) hn)
    (by rw [pair_scale_right,neg_one_mul];exact neg_nonneg.mpr hp)
  filter_upwards [(hc.eventually hf).filter_mono nhdsWithin_le_nhds] with t ht
  rwa [neg_one_smul,smul_neg,←neg_smul]

theorem abs_eventually_small :
    ∀ᶠ t in 𝓝 (0:ℝ), |t|≤1 := by
  filter_upwards [continuous_abs.continuousAt.eventually
    (gt_mem_nhds (show |(0:ℝ)| < 1 by norm_num))] with t ht
  exact le_of_lt ht

theorem axis_not_maximal {s a : ℝ} (hd : 2≤d) (ha : |a|=1) :
    ¬LocalMaximum d (a • axis d s) := by
  intro h
  let t := s-π/2
  have ho : cos (s-t)=0 := by rw [show s-t=π/2 by unfold t;ring,cos_pi_div_two]
  apply h.no_segment (axis_form d t) (spectral_unit_ne (axis_spectral _ _))
  filter_upwards [abs_eventually_small] with z hz
  refine (spectral_le_iff _ _ _).mpr (fun x => ?_)
  rw [trace_add,trace_scale,trace_scale,axis_value,axis_value]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,ha,one_mul,abs_pow,abs_pow]
  exact (add_le_add (circle_power_le hd _)
    ((mul_le_of_le_one_left (by positivity) hz).trans (circle_power_le hd _))).trans_eq
    (axes_abs ho x)

end
end StructureCompetition.BinaryForms
