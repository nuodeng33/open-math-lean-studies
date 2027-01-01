import ResidueFrameCusp

namespace ResidueFrame

variable {R : Type*} [CommRing R] {x t : R}

theorem pulse_cube (h : t*t=0) (x : R) : pulse x t ^ 3=0 := by
  rw [pow_succ,pow_two,pulse_square]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pulse,middle,Matrix.mul_apply,Fin.sum_univ_four,h]

theorem commutes (h : t*t=0) (x : R) :
    cusp x t * pulse x t = pulse x t * cusp x t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pulse,cusp,Matrix.mul_apply,Fin.sum_univ_four,h] <;> ring

theorem trace_plain (x t : R) : Matrix.trace (pulse x t) = 0 := by
  simp [pulse,Matrix.trace,Fin.sum_univ_four]

theorem trace_pair (x t : R) : Matrix.trace (cusp x t * pulse x t) = -2*x*t := by
  simp [cusp,pulse,Matrix.trace,Fin.sum_univ_four]
  ring

theorem cusp_test (h : t*t=0) (x : R) :
    let C := cusp x t
    let U := pulse x t
    C^2=x^3 • (1 : Mat4 R) ∧ C*U=U*C ∧ U^3=0 ∧
      Matrix.trace U=0 ∧ Matrix.trace (C*U)=-2*x*t := by
  exact ⟨by rw [pow_two]; exact cusp_square x t,commutes h x,pulse_cube h x,
    trace_plain x t,trace_pair x t⟩

end ResidueFrame
