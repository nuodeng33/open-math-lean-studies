import GeneralSlice
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace MF01.General
open MvPolynomial
noncomputable section
abbrev Q := MvPolynomial (Fin 3) ℝ

def quadrics (A B Cc : ℝ) : Fin 3 → Q := ![C (2:ℝ)*X 0*X 1+C A*X 0^2,C (2:ℝ)*X 0*X 2+C B*X 0^2,C (2:ℝ)*X 1*X 2+C Cc*X 0^2]

def jac (A B Cc : ℝ) : Matrix (Fin 3) (Fin 3) Q := fun i j => pderiv j (quadrics A B Cc i)

def jacRows (A B Cc : ℝ) : Matrix (Fin 3) (Fin 3) Q := !![C (2:ℝ)*X 1+C (2:ℝ)*C A*X 0,C (2:ℝ)*X 0,0;C (2:ℝ)*X 2+C (2:ℝ)*C B*X 0,0,C (2:ℝ)*X 0;C (2:ℝ)*C Cc*X 0,C (2:ℝ)*X 2,C (2:ℝ)*X 1]

lemma jac_eq (A B Cc:ℝ) : jac A B Cc = jacRows A B Cc := by
  have hc2 : (C (2:ℝ):Q) = 2 := C_eq_natCast 2
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [jac,quadrics,jacRows,pow_two, pderiv_X]
  all_goals rw [hc2]; ring

lemma det_formula (A B Cc:ℝ) : (jac A B Cc).det = C (-16)*X 0*X 1*X 2+C (-8*A)*X 0^2*X 2+C (-8*B)*X 0^2*X 1+C (8*Cc)*X 0^3 := by
  rw [jac_eq,Matrix.det_fin_three]
  have hc2 : (C (2:ℝ):Q)=2 := C_eq_natCast 2
  have hc8 : (C (8:ℝ):Q)=8 := C_eq_natCast 8
  have hc16 : (C (16:ℝ):Q)=16 := C_eq_natCast 16
  norm_num [jacRows,map_mul]
  rw [hc2,hc8,hc16]
  ring

def abc : Fin 3 →₀ ℕ := Finsupp.single 0 1+Finsupp.single 1 1+Finsupp.single 2 1

theorem det_abc_coeff (A B Cc : ℝ) : (jac A B Cc).det.coeff abc = -16 := by
  rw [det_formula]
  have h1 : C (-16:ℝ)*X (0:Fin 3)*X 1*X 2 = monomial abc (-16) := by
    simp only [X,abc,C_apply,monomial_mul_monomial,add_assoc,zero_add,mul_one]
  have h2 : C (-8*A)*X (0:Fin 3)^2*X 2 = monomial (Finsupp.single 0 2+Finsupp.single 2 1) (-8*A) := by
    rw [X_pow_eq_monomial]
    simp only [C_apply,X,monomial_mul_monomial,zero_add,mul_one]
  have h3 : C (-8*B)*X (0:Fin 3)^2*X 1 = monomial (Finsupp.single 0 2+Finsupp.single 1 1) (-8*B) := by
    rw [X_pow_eq_monomial]
    simp only [C_apply,X,monomial_mul_monomial,zero_add,mul_one]
  have h4 : C (8*Cc)*X (0:Fin 3)^3 = monomial (Finsupp.single 0 3) (8*Cc) := by
    simp only [C_apply,X_pow_eq_monomial,monomial_mul_monomial,zero_add,mul_one]
  rw [h1,h2,h3,h4]
  have n2 : Finsupp.single (0:Fin 3) 2+Finsupp.single 2 1 ≠ abc := by
    intro e; have := congrArg (fun p : Fin 3→₀ℕ => p 0) e; norm_num [abc,Finsupp.single_apply] at this
  have n3 : Finsupp.single (0:Fin 3) 2+Finsupp.single 1 1 ≠ abc := by
    intro e; have := congrArg (fun p : Fin 3→₀ℕ => p 0) e; norm_num [abc,Finsupp.single_apply] at this
  have n4 : Finsupp.single (0:Fin 3) 3 ≠ abc := by
    intro e; have := congrArg (fun p : Fin 3→₀ℕ => p 0) e; norm_num [abc,Finsupp.single_apply] at this
  simp [MvPolynomial.coeff_monomial,Ne.symm n2,Ne.symm n3,Ne.symm n4]

/-- The exact symbolic determinant in GENERAL property 2 is nonzero for every
fixed flag, not just a numerical specialization. -/
theorem jac_not_zero (A B Cc:ℝ) : (jac A B Cc).det ≠ 0 := by
  intro h; have e := det_abc_coeff A B Cc; rw [h] at e; norm_num at e

#print axioms actual_quadratic_slice
#print axioms high_zero_unique
#print axioms third_on_hyperplane
#print axioms det_abc_coeff
#print axioms jac_not_zero
end
end MF01.General
