import SecondOriginalHighQuadratic
import SecondActualDualRows

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 12000

private theorem finiteDualSndMul {K:Type} [CommRing K] (x y:DualNumber K):
    (x*y).snd=x.fst*y.snd+x.snd*y.fst:=rfl
private theorem finiteDualFstMul {K:Type} [CommRing K] (x y:DualNumber K):
    (x*y).fst=x.fst*y.fst:=rfl

/-- Mixed component of the actual degree-13 row after retaining the
first-reflection dual algebra. No scalar specialization was used. -/
theorem second_finite_dual_E0 {K:Type} [CommRing K]
    (x H h0 h1:DualNumber K) (hx:x.snd=0)
    (he:6*h0+6*x*h1-H*x^2=0):
    H.snd*x.fst^2=6*h0.snd+6*x.fst*h1.snd:=by
  have h:=congrArg (fun z:DualNumber K=>z.snd) he
  simp only [pow_two,TrivSqZeroExt.snd_sub,TrivSqZeroExt.snd_add,
    finiteDualSndMul,finiteDualFstMul,hx,TrivSqZeroExt.snd_zero,
    show (6:DualNumber K).snd=0 from rfl,
    show (6:DualNumber K).fst=(6:K) from rfl,zero_mul,mul_zero,zero_add,add_zero] at h
  rw [pow_two]
  linear_combination -h

local instance : Algebra ℚ (DualNumber PencilSource):=secondDualRatAlgebra PencilSource

def secondFiniteActualT : (DualNumber PencilSource)[X] :=
  sectionT secondOriginalDualTarget {secondOriginalDualRow with x:=0}

def secondFiniteActualH0 : DualNumber PencilSource :=
  (pOf secondOriginalDualTarget secondFiniteActualT).coeff 7

def secondFiniteActualH1 : DualNumber PencilSource :=
  let W:=wOf secondOriginalDualTarget secondFiniteActualT
  (lOf secondOriginalDualTarget secondFiniteActualT).coeff 3-
    W.coeff 2*secondOriginalDualRow.g-W.coeff 1*secondOriginalDualRow.f

def secondFiniteActualH : DualNumber PencilSource :=
  let w:=secondOriginalDualRow
  let Y:=secondOriginalDualTarget
  120*w.a*w.b-45*(w.a*Y.coeff 29+w.b*Y.coeff 30)+16*Y.coeff 30*Y.coeff 29+Y.coeff 27

/-- Original alpha coordinate is a single first-even physical slot. -/
theorem secondFiniteActualX_snd_zero : secondOriginalDualRow.x.snd=0:=by
  change (C (secondOriginalRawLabels (5:Fin 31))*X^(src₁ (5:Fin 31)%2)).coeff 1=0
  rw [show src₁ (5:Fin 31)%2=0 by decide,pow_zero,mul_one,coeff_C]; rfl

/-- Literal original mixed E0 equation from the already verified eleven
physical rows. It is the input to the reciprocal valuation lemma, with
x equal to the actual coordinate and h0/h1/H the exact physical readouts. -/
theorem secondFiniteActual_high_zero :
    secondFiniteActualH.snd*secondOriginalEvenRow.x^2=
      6*secondFiniteActualH0.snd+6*secondOriginalEvenRow.x*secondFiniteActualH1.snd:=by
  have hy:Centered secondOriginalDualTarget 32:=by
    rw [←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have he:= (actual_second_high_quadratic hy secondOriginalDualRow).1
  change 6*(secS secondOriginalDualTarget secondOriginalDualRow).coeff 7=
    6*secondFiniteActualH0+6*secondOriginalDualRow.x*secondFiniteActualH1-
      secondFiniteActualH*secondOriginalDualRow.x^2 at he
  have hz:=congrFun secondOriginalDual_rows_zero (0:Fin 11)
  change (secS secondOriginalDualTarget secondOriginalDualRow).coeff 7=0 at hz
  rw [hz,mul_zero] at he
  exact second_finite_dual_E0 _ _ _ _ secondFiniteActualX_snd_zero he.symm

#print axioms secondFiniteActual_high_zero
end
end MultiplicationBudget.BReflection.Semilinear
