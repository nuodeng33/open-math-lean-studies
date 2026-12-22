module

public import StructureCompetition.BinaryForms.SignedModes

/-! The exact Bombieri energy is the reciprocal-binomial weighted sum of the squared Fourier coefficients. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

open ComplexConjugate

variable {d j : ℕ} {S : Finset ℝ} {w : ℝ → ℝ}

theorem mode_sample (d : ℕ) (S : Finset ℝ) (w : ℝ → ℝ) (j : ℕ) :
    ∑ s∈S, (w s:ℂ)*cis (mode d j*s)=conj (rawMode d S w j) := by
  rw [rawMode,map_sum]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  rw [map_mul,Complex.conj_ofReal,conj_cis,neg_neg]

theorem weighted_mode (hj : j∈Finset.range (d+1)) (S : Finset ℝ) (w : ℝ → ℝ) :
    fourier d S w j*conj (rawMode d S w j)=
      ((2^d*(‖fourier d S w j‖^2/(d.choose j:ℝ)):ℝ):ℂ) := by
  rw [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_pow,←Complex.mul_conj',
    fourier,map_mul,Complex.conj_ofReal]
  have hp : (d.choose j:ℂ)≠0 := by exact_mod_cast (Nat.choose_pos
    (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).ne'
  push_cast
  field_simp

theorem mixture_energy (d : ℕ) (S : Finset ℝ) (w : ℝ → ℝ) :
    energy d (mixture d S w)/2^d=
      ∑ j∈Finset.range (d+1), ‖fourier d S w j‖^2/(d.choose j:ℝ) := by
  rw [div_eq_iff (by positivity),mul_comm,energy,mixture_pair]
  apply Complex.ofReal_injective
  rw [Finset.mul_sum,Complex.ofReal_sum,Complex.ofReal_sum]
  simp only [Complex.ofReal_mul,mixture_expansion,trigSum,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [←Complex.ofReal_mul,←weighted_mode hj,←mode_sample,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

end
end StructureCompetition.BinaryForms
