module

public import StructureCompetition.BinaryForms.Bernstein

/-! The full complex Fourier expansion indexed by j=0,…,d, with signed frequency d−2j. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

open ComplexConjugate

def trigSum (d : ℕ) (A : ℕ → ℂ) (t : ℝ) :=
  ∑ j∈Finset.range (d+1), A j*cis (mode d j*t)

def rawMode (d : ℕ) (S : Finset ℝ) (w : ℝ → ℝ) (j : ℕ) :=
  ∑ s∈S, (w s:ℂ)*cis (-(mode d j*s))

def fourier (d : ℕ) (S : Finset ℝ) (w : ℝ → ℝ) (j : ℕ) :=
  (((d.choose j:ℝ)/2^d:ℝ):ℂ)*rawMode d S w j

theorem conj_cis (x : ℝ) : conj (cis x)=cis (-x) := by
  rw [cis_cartesian,cis_cartesian,map_add,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,
    Complex.conj_I,sin_neg,cos_neg,Complex.ofReal_neg]
  ring

theorem signed_cosine (d : ℕ) (x : ℝ) :
    ((cos x^d:ℝ):ℂ)=∑ j∈Finset.range (d+1),
      (((d.choose j:ℝ)/2^d:ℝ):ℂ)*cis (mode d j*x) := by
  have hh := add_pow (cis (-x)) (cis x) d
  rw [cis_sym,mul_pow,←Complex.ofReal_pow] at hh
  apply mul_left_cancel₀ (show (2:ℂ)^d≠0 by positivity)
  rw [hh,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [mode_value (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  push_cast
  field_simp

theorem mixture_expansion (d : ℕ) (S : Finset ℝ) (w : ℝ → ℝ) (t : ℝ) :
    (traceForm d (mixture d S w) t:ℂ)=trigSum d (fourier d S w) t := by
  rw [mixture_value,Complex.ofReal_sum]
  simp only [Complex.ofReal_mul,signed_cosine,Finset.mul_sum]
  rw [Finset.sum_comm,trigSum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [fourier,rawMode,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [show mode d j*(t-s)= -(mode d j*s)+mode d j*t by ring,cis_add]
  ring

theorem fourier_symmetry {d j : ℕ} (hj : j≤d) (S : Finset ℝ) (w : ℝ → ℝ) :
    fourier d S w (d-j)=conj (fourier d S w j) := by
  have he : mode d (d-j)= -mode d j := by rw [mode,mode,Nat.cast_sub hj];ring
  rw [fourier,fourier,map_mul,Complex.conj_ofReal,Nat.choose_symm hj,rawMode,rawMode,map_sum]
  congr 1
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [map_mul,Complex.conj_ofReal,conj_cis,he,neg_mul]

end
end StructureCompetition.BinaryForms
