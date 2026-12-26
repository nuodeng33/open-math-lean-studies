module

public import AQuadricResultant.Pencil
public import Mathlib.Algebra.CharZero.Infinite

/-! Exact concrete labels of the rational sixteen-degree sample in ABC/Quadric. -/
@[expose] public section
namespace MultiplicationBudget.AQuadricResultant
open Polynomial
open scoped Classical
noncomputable section

variable (K : Type*) [Field K] [CharZero K]

/-- The target's leading X^16 coefficient and vanishing X^15 coefficient are already
fixed by AQuadric.Input.target. The remaining target labels here are S14=S13=S11=1. -/
def sampleInput : AQuadric.Input K where
  κ := 2
  a := 0
  b := 0
  S i := if i = 14 ∨ i = 13 ∨ i = 11 then 1 else 0
  R _ := 0

/-- Explicit algebraic sample, equal to the real input pencil below. -/
def expectedSample : AResultant.Pencil K where
  c := C (1/2 : K) * (X^2+2)
  a₀ := -(C (1/2 : K)*X^4)-6*X^2
  a₁ := X^3+6*X
  a₂ := 2*X
  b := X^3+6*X
  J := -2*X^2-8
  κ := 2
  axis := -2
  mixed := -2

namespace SampleInput
open AQuadric
open AQuadric.Input

omit [CharZero K] in
theorem p : (sampleInput K).p = 1 := by norm_num [sampleInput, Input.p]
omit [CharZero K] in
theorem q : (sampleInput K).q = 1 := by norm_num [sampleInput, Input.q]
omit [CharZero K] in
theorem T : (sampleInput K).T = 1 := by norm_num [sampleInput, Input.T]
omit [CharZero K] in
theorem middle : (sampleInput K).middle = 0 := by norm_num [sampleInput, Input.middle, Input.B]
theorem offset : (sampleInput K).offset = 2 := by
  norm_num [sampleInput, Input.offset, Input.T, Input.M, Input.A]
theorem disc : (sampleInput K).disc = -8 := by
  rw [Input.disc, middle, T, offset]
  norm_num

omit [CharZero K] in
theorem axis : (sampleInput K).axis = -2 := by norm_num [sampleInput, Input.axis]
omit [CharZero K] in
theorem mixed : (sampleInput K).mixed = -2 := by norm_num [sampleInput, Input.mixed, Input.D10]
omit [CharZero K] in
theorem cUW : (sampleInput K).cUW = -8 := by norm_num [sampleInput, Input.cUW]
omit [CharZero K] in
theorem cULW : (sampleInput K).cULW = 0 := by norm_num [sampleInput, Input.cULW]
omit [CharZero K] in
theorem cULL : (sampleInput K).cULL = 0 := by norm_num [sampleInput, Input.cULL]
omit [CharZero K] in
theorem cWLL : (sampleInput K).cWLL = 0 := by norm_num [sampleInput, Input.cWLL]
omit [CharZero K] in
theorem cLLL : (sampleInput K).cLLL = 0 := by norm_num [sampleInput, Input.cLLL]
omit [CharZero K] in
theorem cUU : (sampleInput K).cUU = 0 := by norm_num [sampleInput, Input.cUU]
theorem cUL : (sampleInput K).cUL = 6 := by norm_num [sampleInput, Input.cUL]
theorem cWL : (sampleInput K).cWL = 6 := by norm_num [sampleInput, Input.cWL]
theorem cLL : (sampleInput K).cLL = -12 := by norm_num [sampleInput, Input.cLL]
omit [CharZero K] in
theorem rU : (sampleInput K).rU = 0 := by norm_num [sampleInput, Input.rU]
omit [CharZero K] in
theorem rW : (sampleInput K).rW = 0 := by norm_num [sampleInput, Input.rW]
omit [CharZero K] in
theorem rL : (sampleInput K).rL = 0 := by norm_num [sampleInput, Input.rL]

theorem pencil_eq : (sampleInput K).resultantPencil = expectedSample K := by
  unfold Input.resultantPencil expectedSample
  rw [p,q,T,middle,offset,axis,mixed,cUW,cULW,cULL,cWLL,cLLL,cUU,cUL,cWL,cLL,rU,rW,rL]
  change (AResultant.Pencil.mk _ _ _ _ _ _ (2:K) _ _) = _
  congr 1 <;> apply Polynomial.funext <;> intro x <;>
    simp [sampleInput,AQuadricResultant.eval_ofFn_scalar,Fin.sum_univ_succ,eval_add,eval_mul,eval_pow] <;>
    ring

end SampleInput
end
end MultiplicationBudget.AQuadricResultant
