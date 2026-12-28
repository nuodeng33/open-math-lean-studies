module

public import StructureCompetition.BinaryForms.Closest

/-! Cauchy–Schwarz and a direct bound on radial normalization in Bombieri distance. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P Q : ℝ[X]}

theorem bombieri_nonneg (d : ℕ) (P : ℝ[X]) : 0≤bombieri d P := Real.sqrt_nonneg _

theorem pair_le_bombieri (hp : Form d P) (hq : Form d Q) :
    pair d P Q≤bombieri d P*bombieri d Q := by
  by_cases h : P=0
  · simp [h,pair,bombieri,energy]
  by_cases g : Q=0
  · simp [g,pair,bombieri,energy]
  have hpos := mul_pos (bombieri_pos hp h) (bombieri_pos hq g)
  have he := energy_nonneg d (bombieri d Q • P-bombieri d P • Q)
  rw [energy_difference,energy_scale,energy_scale,pair_scale,pair_scale_right,
    ←bombieri_sq d P,←bombieri_sq d Q] at he
  apply (mul_le_mul_iff_right₀ hpos).mp
  linarith only [he]

theorem bombieri_distance (hp : Form d P) (hq : Form d Q) :
    |bombieri d P-bombieri d Q|≤bombieri d (P-Q) := by
  apply abs_le_of_sq_le_sq _ (bombieri_nonneg _ _)
  rw [bombieri_sq,energy_difference,←bombieri_sq d P,←bombieri_sq d Q]
  linarith only [pair_le_bombieri hp hq]

theorem bombieri_triangle (hp : Form d P) (hq : Form d Q) :
    bombieri d (P+Q)≤bombieri d P+bombieri d Q := by
  apply (sq_le_sq₀ (bombieri_nonneg _ _)
    (add_nonneg (bombieri_nonneg _ _) (bombieri_nonneg _ _))).mp
  have he := energy_step d P Q 1
  rw [one_smul] at he
  rw [bombieri_sq,he,←bombieri_sq d P,←bombieri_sq d Q]
  linarith only [pair_le_bombieri hp hq]

theorem unit_nonzero (hp : Form d P) (hu : energy d P=1) : P≠0 :=
  (energy_zero_iff hp).not.mp (hu.trans_ne one_ne_zero)

theorem energy_unit (hp : Form d P) (hn : P≠0) : energy d ((bombieri d P)⁻¹ • P)=1 := by
  rw [energy_scale,←bombieri_sq,←mul_pow,inv_mul_cancel₀ (bombieri_pos hp hn).ne',one_pow]

theorem unit_distance (hp : Form d P) (hu : energy d P=1) (hq : Form d Q) (hn : Q≠0) :
    energy d ((bombieri d Q)⁻¹ • Q-P)≤4*energy d (Q-P) := by
  let u := bombieri d Q
  have h : 0<u := bombieri_pos hq hn
  have he : bombieri d P=1 := by rw [bombieri,hu,Real.sqrt_one]
  have hdist := bombieri_distance hq hp
  rw [he,abs_sub_comm] at hdist
  have hm := pow_le_pow_left₀ (abs_nonneg _) hdist 2
  rw [sq_abs,bombieri_sq] at hm
  have hi : u⁻¹ • Q-P=(1-u) • (u⁻¹ • Q)+(Q-P) := by
    rw [sub_smul,one_smul,smul_inv_smul₀ h.ne',←add_sub_assoc,sub_add_cancel]
  rw [hi]
  refine (energy_triangle _ _ _).trans ?_
  rw [energy_scale,energy_unit hq hn,mul_one]
  unfold u
  linarith only [hm]

end
end StructureCompetition.BinaryForms
