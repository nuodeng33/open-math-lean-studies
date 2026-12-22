module

public import StructureCompetition.BinaryForms.ModeEnergy

/-! Real binary forms have a conjugate-symmetric Fourier profile, with the top amplitude equal to twice the extreme coefficient norm. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

open ComplexConjugate

variable {d : ℕ} {P : ℝ[X]}

structure FourierData (d : ℕ) (P : ℝ[X]) (A : ℕ → ℂ) : Prop where
  form : Form d P
  values : ∀ t, (traceForm d P t:ℂ)=trigSum d A t
  reflection : ∀ j≤d, A (d-j)=conj (A j)
  weighted : energy d P/2^d=∑ j∈Finset.range (d+1), ‖A j‖^2/(d.choose j:ℝ)
  amplitude : topAmplitude d P=2*‖A 0‖

theorem imaginary_power (d : ℕ) (s : ℝ) :
    Polynomial.aeval Complex.I (axis d s)=cis (d*s) := by
  have he : axis d s=axis 1 s^d := by simp [axis,atom]
  rw [he,map_pow,imaginary_axis,cis_mul]

theorem imaginary_mixture (d : ℕ) (S : Finset ℝ) (w : ℝ → ℝ) :
    Polynomial.aeval Complex.I (mixture d S w)=conj (rawMode d S w 0) := by
  rw [mixture,map_sum,←mode_sample]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  rw [map_smul,Complex.real_smul,imaginary_power]
  simp [mode]

theorem mixture_amplitude (hd : 0<d) (S : Finset ℝ) (w : ℝ → ℝ) :
    topAmplitude d (mixture d S w)=2*‖fourier d S w 0‖ := by
  rw [topAmplitude,imaginary_mixture,Complex.norm_conj,fourier,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,Nat.choose_zero_right,Nat.cast_one,abs_of_pos (by positivity)]
  conv_rhs => rw [show (2:ℝ)^d=2^(d-1)*2 by rw [←pow_succ,Nat.sub_add_cancel hd]]
  field_simp

theorem fourier_data (hd : 0<d) (hp : Form d P) : ∃ A, FourierData d P A := by
  obtain ⟨S,w,rfl⟩ := hp.as_mixture
  exact ⟨fourier d S w,hp,mixture_expansion _ _ _,fun _ hj => fourier_symmetry hj _ _,
    mixture_energy _ _ _,mixture_amplitude hd _ _⟩

end
end StructureCompetition.BinaryForms
