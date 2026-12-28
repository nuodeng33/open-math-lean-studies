module

public import StructureCompetition.SevenMarks.Moving
public import Mathlib.Algebra.Polynomial.Derivative

/-! Simple roots with a nonzero second row have trivial vertical kernel. -/
@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

theorem Curve.row_slope (y : Curve) (i : Fin 6) (t : ℝ) :
    eval t (derivative (y.row i)) = y.velocity t i := by
  simp [row,velocity,derivative_mul]
  ring

theorem Curve.first_slope (y : Curve) (t : ℝ) :
    eval t (derivative y.rA) = dRa y.axes (y.atRow t) (y.velocity t) := by
  simp only [rA,Curve.d,Curve.f,dRa,dD,dLeft,left,D,derivative_sub,derivative_add,
    derivative_mul,derivative_C,derivative_pow,eval_add,eval_sub,eval_mul,
    eval_zero,eval_C,eval_pow,evaluate,row_slope]
  norm_num
  ring

theorem tangent_kernel {s : Axes} {z d : Quad} (h : s.2.2 ≠ 0)
    (a : z.a ≠ 0) (i : Q s z 1 ≠ 0) (e : tangent s z d = 0) : d = origin := by
  have one := congrFun e 0
  have two := congrFun e 1
  have three := congrFun e 2
  have four := congrFun e 3
  have six := congrFun e 5
  simp [tangent,cross,rowsVector,polar] at one two three four six
  have da : d.a = 0 := one.resolve_left a
  have dc : d.c = 0 :=
    (mul_eq_zero.mp (show z.a*d.c = 0 by rw [da] at two;linarith only [two])).resolve_left a
  have dd : d.d = 0 :=
    (mul_eq_zero.mp (show z.a*d.d = 0 by rw [da] at three;linarith only [three])).resolve_left a
  have db : d.b = 0 := by
    by_contra ne
    have zz : z.b = 0 := by
      have eq : s.2.2 * z.b * d.b = 0 := by rw [dc,dd] at six;linarith only [six]
      exact (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right ne)).resolve_left h
    have c := (mul_eq_zero.mp (show d.b*z.c = 0 by rw [dc,zz] at four;linarith only [four])).resolve_left ne
    simp [six_Q,c] at i
  exact quad_equal da db dc dd

theorem Curve.regular_simple {y : Curve} {z : Quad} {t : ℝ} (v : y.valid)
    (sq : y.atRow t = Q y.axes z) (one : y.atRow t 1 ≠ 0)
    (simpRoot : eval t (derivative y.rA) ≠ 0) : y.regular (some t) z := by
  change rigid y.axes z (y.velocity t)
  intro ρ d eq
  have zero := (tangent_tests v.1 z d).1
  rw [←sq,eq] at zero
  have linear : dRa y.axes (y.atRow t) (ρ • y.velocity t) =
      ρ * eval t (derivative y.rA) := by
    rw [y.first_slope]
    simp only [dRa,dLeft,dD,Pi.smul_apply,smul_eq_mul]
    ring
  have r := (mul_eq_zero.mp (linear.symm.trans zero)).resolve_right simpRoot
  rw [r,zero_smul] at eq
  rw [sq] at one
  have a : z.a ≠ 0 := by intro hz;simp [six_Q,hz] at one
  exact ⟨r,tangent_kernel v.1 a one eq⟩

end
end StructureCompetition.SevenMarks
