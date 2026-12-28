module

public import StructureCompetition.BinaryForms.Moment

/-! An exact finite quadrature formula for radial pairing, together with a coefficient-space Schwarz inequality. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

variable {d e : ℕ} {P Q : ℝ[X]}

open Real
variable {n N : ℕ}

theorem pair_sum {ι : Type*} (S : Finset ι) (p : ι → ℝ[X]) (d : ℕ) (Q : ℝ[X]) :
    pair d (∑ i ∈ S, p i) Q=∑ i ∈ S, pair d (p i) Q := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [pair]
  | @insert s S hn ih => rw [Finset.sum_insert hn,Finset.sum_insert hn,pair_add,ih]

theorem radial_pair (h : 2*n<N) (Q : ℝ[X]) :
    moment n N*pair (2*n) (radial n) Q = ∑ t ∈ mesh N, traceForm (2*n) Q t := by
  rw [←pair_scale,←sample_identity h,sampleSum,pair_sum,mesh,
    Finset.sum_image (sample_monotone (Nat.zero_lt_of_lt h)).injective.injOn]
  apply Finset.sum_congr rfl
  intro i _
  rw [pair_comm,pair_atom,traceForm]

theorem moment_energy (h : 2*n<N) : moment n N*energy (2*n) (radial n)=N := by
  rw [energy,radial_pair h]
  simp only [radial_trace,Finset.sum_const,mesh_card (Nat.zero_lt_of_lt h),nsmul_eq_mul,mul_one]

theorem moment_positive (h : 2*n<N) : 0<moment n N := by
  have he := moment_energy h
  have hp : 0<(N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt h
  exact pos_of_mul_pos_left (he.symm ▸ hp) (energy_nonneg _ _)

theorem radial_energy (n : ℕ) :
    energy (2*n) (radial n)=2^(2*n)/(Nat.centralBinom n:ℝ) := by
  have h : 2*n<2*n+1 := by omega
  apply mul_left_cancel₀ (moment_positive h).ne'
  rw [moment_energy h,mul_div_assoc',moment_exact h,mul_div_cancel_right₀]
  exact Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero n)

theorem radial_ratio (n : ℕ) :
    ratio (2*n) (radial n)^2=(Nat.centralBinom n:ℝ)/2^(2*n) := by
  rw [ratio_sq,radial_spectral,radial_energy,one_pow,one_div,inv_div]

theorem pair_square_le (h : Form d P) (Q : ℝ[X]) :
    pair d P Q^2 ≤ energy d P * energy d Q := by
  by_cases hz : P=0
  · simp [hz,pair,energy]
  have hp := energy_pos h hz
  have e := energy_nonneg d ((pair d P Q) • P + (-energy d P) • Q)
  rw [energy_step,energy_scale,pair_scale] at e
  apply le_of_mul_le_mul_left _ hp
  linarith only [e]

end
end StructureCompetition.BinaryForms
