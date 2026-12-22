module

public import StructureCompetition.BinaryForms.Core

/-! The Bombieri inner product on the full real coefficient space of each degree. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

variable {d e : ℕ} {P Q : ℝ[X]}

def pair (d : ℕ) (P Q : ℝ[X]) : ℝ :=
  ∑ j ∈ Finset.range (d+1), P.coeff j * Q.coeff j / (d.choose j : ℝ)

def energy (d : ℕ) (P : ℝ[X]) := pair d P P

def bombieri (d : ℕ) (P : ℝ[X]) := Real.sqrt (energy d P)

theorem pair_comm (d : ℕ) (P Q : ℝ[X]) : pair d P Q=pair d Q P := by
  unfold pair
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]

theorem pair_add (d : ℕ) (P Q R : ℝ[X]) :
    pair d (P+Q) R=pair d P R+pair d Q R := by
  simp only [pair,coeff_add,add_mul,add_div,Finset.sum_add_distrib]

theorem pair_add_right (d : ℕ) (P Q R : ℝ[X]) :
    pair d P (Q+R)=pair d P Q+pair d P R := by
  rw [pair_comm,pair_add,pair_comm _ Q,pair_comm _ R]

theorem pair_sub (d : ℕ) (P Q R : ℝ[X]) :
    pair d (P-Q) R=pair d P R-pair d Q R := by
  simp only [pair,coeff_sub,sub_mul,sub_div,Finset.sum_sub_distrib]

theorem pair_sub_right (d : ℕ) (P Q R : ℝ[X]) :
    pair d P (Q-R)=pair d P Q-pair d P R := by
  rw [pair_comm,pair_sub,pair_comm _ Q,pair_comm _ R]

theorem pair_scale (d : ℕ) (P Q : ℝ[X]) (a : ℝ) : pair d (a • P) Q=a*pair d P Q := by
  simp only [pair,smul_eq_C_mul,coeff_C_mul,Finset.mul_sum,mul_assoc,mul_div_assoc]

theorem pair_scale_right (d : ℕ) (P Q : ℝ[X]) (a : ℝ) : pair d P (a • Q)=a*pair d P Q := by
  rw [pair_comm,pair_scale,pair_comm _ Q]

theorem energy_eq (d : ℕ) (P : ℝ[X]) :
    energy d P = ∑ j ∈ Finset.range (d+1), P.coeff j ^ 2 / (d.choose j : ℝ) := by
  simp only [energy,pair,sq]

theorem energy_nonneg (d : ℕ) (P : ℝ[X]) : 0≤energy d P := by
  rw [energy_eq]
  exact Finset.sum_nonneg (fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))

theorem weight_pos (d : ℕ) {j : ℕ} (hj : j∈Finset.range (d+1)) :
    0<(d.choose j:ℝ) := by
  exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

theorem energy_zero_iff (h : Form d P) : energy d P=0 ↔ P=0 := by
  rw [energy_eq,Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))]
  constructor
  · intro he
    ext i
    rw [coeff_zero]
    by_cases hi : i∈Finset.range (d+1)
    · exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp (he _ hi)).resolve_right (weight_pos _ hi).ne')
    exact h.coeff_zero (by rw [Finset.mem_range] at hi;omega)
  · rintro rfl
    simp

theorem energy_pos (h : Form d P) (hne : P≠0) : 0<energy d P :=
  lt_of_le_of_ne (energy_nonneg d P) (Ne.symm ((energy_zero_iff h).not.mpr hne))

theorem bombieri_sq (d : ℕ) (P : ℝ[X]) : bombieri d P^2 = energy d P :=
  Real.sq_sqrt (energy_nonneg _ _)

theorem bombieri_pos (h : Form d P) (hne : P≠0) : 0<bombieri d P :=
  Real.sqrt_pos.mpr (energy_pos h hne)

theorem energy_scale (d : ℕ) (P : ℝ[X]) (c : ℝ) :
    energy d (c • P)=c^2*energy d P := by
  rw [energy,pair_scale,pair_scale_right,energy,sq,mul_assoc]

theorem energy_step (d : ℕ) (P Q : ℝ[X]) (t : ℝ) :
    energy d (P+t • Q) = energy d P+2*t*pair d P Q+t^2*energy d Q := by
  simp only [energy,pair_add,pair_add_right,pair_scale,pair_scale_right,pair_comm d Q P]
  ring

theorem energy_difference (d : ℕ) (P Q : ℝ[X]) :
    energy d (P-Q) = energy d P-2*pair d P Q+energy d Q := by
  simp only [energy,pair_sub,pair_sub_right,pair_comm d Q P]
  ring

end
end StructureCompetition.BinaryForms
