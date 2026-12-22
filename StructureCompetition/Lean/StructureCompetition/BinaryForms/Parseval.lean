module

public import StructureCompetition.BinaryForms.OrthogonalModes

/-! Exact discrete Parseval identity and the coefficient formula for angular differentiation. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

open ComplexConjugate

variable {d j : ℕ} {P : ℝ[X]} {A : ℕ → ℂ}

theorem trig_extract (hj : j∈Finset.range (d+1)) (A : ℕ → ℂ) :
    ∑ n∈Finset.range (d+1), trigSum d A (n*step (d+1)) *
      conj (cis (mode d j*(n*step (d+1))))=A j*((d+1:ℕ):ℂ) := by
  simp only [trigSum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp only [←Finset.mul_sum]
  rw [Finset.sum_eq_single_of_mem j hj,mode_orthogonal hj hj,ite_eq_left rfl]
  intro k hk hne
  rw [mode_orthogonal hk hj,ite_eq_right hne,mul_zero]

theorem trig_inner (d : ℕ) (A B : ℕ → ℂ) :
    ∑ n∈Finset.range (d+1), trigSum d A (n*step (d+1)) * conj (trigSum d B (n*step (d+1))) =
      ((d+1:ℕ):ℂ)*∑ j∈Finset.range (d+1), A j*conj (B j) := by
  have he (t : ℝ) :
      trigSum d A t*conj (trigSum d B t) =
        ∑ j∈Finset.range (d+1), trigSum d A t*conj (cis (mode d j*t))*conj (B j) := by
    conv_lhs => rhs;rw [trigSum,map_sum]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by rw [map_mul];ring)
  simp only [he]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [←Finset.sum_mul,trig_extract hj]
  ring

theorem trig_parseval (d : ℕ) (A : ℕ → ℂ) :
    ∑ n∈Finset.range (d+1), ‖trigSum d A (n*step (d+1))‖^2 =
      ((d+1:ℕ):ℝ)*∑ j∈Finset.range (d+1), ‖A j‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_natCast,Complex.ofReal_pow,
    ←Complex.mul_conj']
  exact trig_inner _ _ _

def diffMode (d : ℕ) (A : ℕ → ℂ) (j : ℕ) := A j*(mode d j:ℂ)*Complex.I

theorem trig_differentiated (d : ℕ) (A : ℕ → ℂ) (t : ℝ) :
    HasDerivAt (trigSum d A) (trigSum d (diffMode d A) t) t := by
  have he : trigSum d A=∑ j∈Finset.range (d+1), fun x => A j*cis (mode d j*x) :=
    funext (fun x => by rw [Finset.sum_apply];rfl)
  rw [he]
  apply HasDerivAt.sum
  intro j _
  have h := ((((hasDerivAt_id' t).const_mul (mode d j)).ofReal_comp.mul_const
    Complex.I).cexp.const_mul (A j))
  convert h using 1
  all_goals simp only [diffMode,cis,mul_one]
  ring

theorem FourierData.derivative (h : FourierData d P A) (t : ℝ) :
    (traceForm d (rotor d P) t:ℂ)=trigSum d (diffMode d A) t := by
  have he := (trace_derivative h.form t).ofReal_comp
  rw [show (fun x => (traceForm d P x:ℂ))=trigSum d A from funext h.values] at he
  exact he.unique (trig_differentiated _ _ _)

end
end StructureCompetition.BinaryForms
