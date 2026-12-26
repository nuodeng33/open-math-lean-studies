module

public import AQuadricResultant.Pencil

/-! Concrete cleared derivatives, before invoking the original high-row theorem. -/
@[expose] public section
namespace MultiplicationBudget.AQuadric.Input
open Polynomial
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K] (d : Input K)

theorem pencil_w_raw (u l : K) (hu : u ≠ 0) :
    d.resultantPencil.c.eval l/u = d.conic l/(2*u) := by
  rw [d.pencil_c_eval]
  field_simp

theorem pencil_f_raw (u l : K) (hu : u ≠ 0) :
    (d.resultantPencil.f.eval (C u)).eval l =
      u^4*(d.du u (d.conic l/(2*u)) l -
        d.dw u (d.conic l/(2*u)) l * (d.conic l/(2*u))/u) := by
  rw [AQuadricResultant.eval_f_chart _ _ _ hu, d.pencil_w_raw u l hu,
    d.pencil_du, d.pencil_dw]

theorem pencil_g_raw (u l : K) (hu : u ≠ 0) :
    (d.resultantPencil.g.eval (C u)).eval l =
      u^3*(d.dl u (d.conic l/(2*u)) l -
        d.dw u (d.conic l/(2*u)) l*d.normal l/(2*u)) := by
  rw [AQuadricResultant.eval_g_chart _ _ _ hu, d.pencil_w_raw u l hu,
    d.pencil_dl, d.pencil_dw, d.pencil_c_deriv]
  field_simp
  ring

theorem conic_ne_iff (l : K) : d.conic l ≠ 0 ↔ d.resultantPencil.c.eval l ≠ 0 := by
  rw [d.pencil_c_eval]
  simp [div_eq_zero_iff]

end
end MultiplicationBudget.AQuadric.Input
