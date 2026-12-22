module

public import StructureCompetition.BinaryForms.Parseval

/-! The integrated refined Bernstein inequality by exact quadrature on d+1 projective samples. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {A : ℕ → ℂ}

theorem diff_norm (d j : ℕ) (A : ℕ → ℂ) :
    ‖diffMode d A j‖^2=‖A j‖^2*mode d j^2 := by
  rw [diffMode,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs]

theorem parseval_real (d : ℕ) (P : ℝ[X]) (A : ℕ → ℂ)
    (he : ∀ t, (traceForm d P t:ℂ)=trigSum d A t) :
    ∑ n∈Finset.range (d+1), traceForm d P (n*step (d+1))^2 =
      ((d+1:ℕ):ℝ)*∑ j∈Finset.range (d+1), ‖A j‖^2 := by
  have h := trig_parseval d A
  simpa only [←he,Complex.norm_real,Real.norm_eq_abs,sq_abs] using h

theorem FourierData.integrated (h : FourierData d P A) (hd : 0<d) (hf : Feasible d P) :
    ∑ j∈Finset.range (d+1), ‖A j‖^2*(1+(mode d j/d)^2)≤1 := by
  have hv := Finset.sum_le_sum (s := Finset.range (d+1))
    (fun n _ => bernstein hd h.form hf (n*step (d+1)))
  simp only [Finset.sum_add_distrib,div_pow,←Finset.sum_div,parseval_real d P A h.values,
    parseval_real _ _ _ h.derivative,diff_norm,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,mul_one] at hv
  apply (mul_le_mul_iff_right₀ (by positivity : 0<((d+1:ℕ):ℝ))).mp
  simp only [mul_add,div_pow,mul_one,←mul_div_assoc,Finset.sum_add_distrib,←Finset.sum_div]
  exact hv

end
end StructureCompetition.BinaryForms
