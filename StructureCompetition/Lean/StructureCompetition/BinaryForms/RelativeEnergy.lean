module

public import StructureCompetition.BinaryForms.LargestShare

/-! A direct normalized-energy estimate from the integrated Bernstein identity and the tail cost. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]}

theorem Balanced.energy_one (h : Balanced d P) : 1≤energy d P := by
  obtain ⟨S,w,g⟩ := h
  obtain ⟨t,ht⟩ := g.nonempty
  have hh := pair_square_le (axis_form d t) P
  rwa [axis_pair,(g.sign t ht).square,axis,energy_atom d (cos_sq_add_sin_sq _),one_mul] at hh

theorem half_tail_cost (hd : 0<d) : (d:ℝ)/2≤tailCost d := by
  rw [tailCost,←sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg ((d:ℝ)-2)]

theorem relative_upper (hd : 3≤d) (hp : Form d P) (hf : Feasible d P) :
    relativeEnergy d P≤topAmplitude d P^2+2*(1-topAmplitude d P^2)/d := by
  have hd' : 0<d := by omega
  obtain ⟨A,ha⟩ := fourier_data hd' hp
  have hh := mul_le_mul_of_nonneg_right (half_tail_cost hd')
    (sub_nonneg.mpr (top_projection hp hd'))
  rw [relativeEnergy,←sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linarith only [hh,ha.top_bound hd hf]

theorem Balanced.coarse_amplitude (h : Balanced d P) (hd : 3≤d)
    (hn : ¬Harmonic d P) : topAmplitude d P≤2/((d:ℝ)-2) := by
  have hh : (3:ℝ)≤d := by exact_mod_cast hd
  have ht := h.top_bound hd hn
  apply ht.trans
  rw [div_le_div_iff₀ (by
      have hc := cost_large hd
      unfold tailCost at hc
      linarith only [hc]) (by linarith only [hh])]
  have hv : (4:ℝ)-d≤4/d := (le_div_iff₀ (by positivity)).mpr (by
    linarith only [sq_nonneg ((d:ℝ)-2)])
  rw [div_eq_mul_inv] at hv ⊢
  linarith only [hv]

theorem Balanced.coarse_energy (h : Balanced d P) (hd : 8≤d)
    (hn : ¬Harmonic d P) : relativeEnergy d P≤3/(d:ℝ) := by
  have hh : (8:ℝ)≤d := by exact_mod_cast hd
  have ha := pow_le_pow_left₀ (top_nonneg _ _) (h.coarse_amplitude (by omega) hn) 2
  have ht : topAmplitude d P^2≤1/(d:ℝ) := ha.trans (by
    rw [div_pow,div_le_div_iff₀ (sq_pos_of_pos (by linarith only [hh])) (by positivity)]
    linarith only [mul_nonneg (sub_nonneg.mpr hh) (Nat.cast_nonneg d : 0≤(d:ℝ))])
  obtain ⟨hp,hf,_⟩ := supporting_iff.mpr h
  apply (relative_upper (by omega) hp hf.le).trans
  have hv := div_le_div_of_nonneg_right
    (show 2*(1-topAmplitude d P^2)≤2 by linarith only [sq_nonneg (topAmplitude d P)])
    (Nat.cast_nonneg d : 0≤(d:ℝ))
  exact (add_le_add ht hv).trans_eq (by rw [←add_div];norm_num)

end
end StructureCompetition.BinaryForms
