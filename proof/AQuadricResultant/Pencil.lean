module

public import AQuadric.Potential
public import AQuadricResultant.Quadratic

/-! The original potential's coefficients and the Pencil parameter. -/
@[expose] public section
namespace MultiplicationBudget.AQuadric.Input
open Polynomial
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K] (d : Input K)

/-- The Laurent coefficients of the same potential in AQuadric.Potential. -/
def resultantPencil : AResultant.Pencil K where
  c := ofFn 3 ![d.offset/2,-d.middle/2,d.T/2]
  a₀ := ofFn 5 ![0,d.rL,d.cLL/2,d.cLLL/3,-d.p*d.q/2]
  a₁ := ofFn 4 ![d.rU,d.cUL,d.cULL,d.q]
  a₂ := ofFn 2 ![d.cUU/2,d.κ*d.T]
  b := ofFn 4 ![d.rW,d.cWL,d.cWLL,d.p]
  J := ofFn 3 ![d.cUW,d.cULW,-2]
  κ := d.κ
  axis := d.axis
  mixed := d.mixed

theorem pencil_bounds (ht : d.T ≠ 0) : d.resultantPencil.Bounds := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact Nat.le_of_lt_succ (ofFn_natDegree_lt (by decide) _)
    · change (ofFn 3 ![d.offset/2,-d.middle/2,d.T/2]).coeff 2 ≠ 0
      rw [ofFn_coeff_eq_val_of_lt _ (by decide)]
      change d.T/2 ≠ 0
      exact div_ne_zero ht (by norm_num)
  all_goals exact Nat.le_of_lt_succ (ofFn_natDegree_lt (by decide) _)

theorem pencil_c_coprime (hd : d.disc ≠ 0) :
    IsCoprime d.resultantPencil.c d.resultantPencil.c.derivative := by
  change IsCoprime (AQuadricResultant.quad (d.T/2) (-d.middle/2) (d.offset/2))
    (AQuadricResultant.quad (d.T/2) (-d.middle/2) (d.offset/2)).derivative
  apply AQuadricResultant.quad_coprime
  have he : 4*(d.T/2)*(d.offset/2)-(-d.middle/2)^2 = -d.disc/4 := by
    unfold disc
    ring
  rw [he]
  exact div_ne_zero (neg_ne_zero.mpr hd) (by norm_num)

theorem pencil_c_eval (l : K) : d.resultantPencil.c.eval l = d.conic l/2 := by
  simp [resultantPencil, AQuadricResultant.eval_ofFn_scalar, Fin.sum_univ_succ, conic]
  ring

theorem pencil_c_deriv (l : K) :
    d.resultantPencil.c.derivative.eval l = -d.normal l/2 := by
  simp [resultantPencil, AQuadricResultant.eval_derivative_ofFn_scalar, Fin.sum_univ_succ, normal]
  ring

theorem pencil_du (l u w : K) :
    AQuadricResultant.du d.resultantPencil l u w = d.du u w l := by
  simp [AQuadricResultant.du, resultantPencil, AQuadricResultant.eval_ofFn_scalar,
    Fin.sum_univ_succ, Input.du]
  ring

omit [CharZero K] in
theorem pencil_dw (l u w : K) :
    AQuadricResultant.dw d.resultantPencil l u w = d.dw u w l := by
  simp [AQuadricResultant.dw, resultantPencil, AQuadricResultant.eval_ofFn_scalar,
    Fin.sum_univ_succ, Input.dw]
  ring

theorem pencil_dl (l u w : K) :
    AQuadricResultant.dl d.resultantPencil l u w = d.dl u w l := by
  simp [AQuadricResultant.dl, resultantPencil, AQuadricResultant.eval_derivative_ofFn_scalar,
    Fin.sum_univ_succ, Input.dl]
  ring


end
end MultiplicationBudget.AQuadric.Input
