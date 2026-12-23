module

public import StructureCompetition.BinaryForms.DerivativePeak

/-! Compress the even critical polynomial to one coefficient per conjugate frequency pair index. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d j : ℕ} {P : ℝ[X]} {A : ℕ → ℂ}

def criticalModes (d : ℕ) (A : ℕ → ℂ) :=
  ∑ j∈Finset.range (d+1), C (diffMode d A j/(d:ℂ))*X^(d-j)

theorem criticalModes_value (d : ℕ) (A : ℕ → ℂ) (z : ℂ) :
    (criticalModes d A).eval z=∑ j∈Finset.range (d+1), diffMode d A j/d*z^(d-j) := by
  simp only [criticalModes,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]

theorem criticalModes_coeff (A : ℕ → ℂ) (hj : j≤d) :
    (criticalModes d A).coeff j=diffMode d A (d-j)/d := by
  rw [criticalModes,finsetSum_coeff,Finset.sum_eq_single_of_mem (d-j)
    (Finset.mem_range.mpr (by omega)),coeff_C_mul_X_pow,ite_eq_left (by omega : j=d-(d-j))]
  intro k hk hne
  rw [Finset.mem_range] at hk
  rw [coeff_C_mul_X_pow,ite_eq_right (by omega : j≠d-k)]

theorem degree_power_factor (a z : ℂ) (n : ℕ) :
    z*(a*(n*z^(n-1)))=n*(a*z^n) := by
  cases n with
  | zero => simp
  | succ n => rw [Nat.succ_sub_one,pow_succ];ring

theorem criticalModes_square (hd : 0<d) (A : ℕ → ℂ) (z : ℂ) :
    2*d*(criticalModes d A).eval (z^2)=
      Complex.I*(diskCritical d (diskPolynomial d A)).eval z := by
  rw [diskCritical_eval,criticalModes_value,disk_value,diskPolynomial,derivative_sum,
    eval_finsetSum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have ht := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  simp only [derivative_C_mul,derivative_X_pow,eval_mul,eval_C,eval_pow,eval_X]
  rw [degree_power_factor,←pow_mul,diffMode,mode,Nat.cast_mul,Nat.cast_sub ht]
  push_cast
  field_simp
  ring

theorem FourierData.criticalModes_center (h : FourierData d P A) (hd : 0<d) :
    ‖(criticalModes d A).eval 0‖=topAmplitude d P/2 := by
  rw [←coeff_zero_eq_eval_zero,criticalModes_coeff _ (Nat.zero_le d),diffMode,
    h.reflection _ (Nat.zero_le d),Nat.sub_zero,mode,show (d:ℝ)-2*d= -(d:ℝ) by ring,
    norm_div,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_nonneg (Nat.cast_nonneg _),
    Complex.norm_natCast,h.amplitude]
  field_simp

end
end StructureCompetition.BinaryForms
