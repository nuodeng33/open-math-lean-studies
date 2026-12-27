import SecondFiniteMixedCubic
import SecondFiniteActualCubicRows
import SecondFiniteActualHighRow

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
  MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000
local instance : Algebra ℚ (DualNumber PencilSource):=secondDualRatAlgebra PencilSource

def secondFiniteActualA8 : DualNumber PencilSource:=8*secondOriginalDualRow.a-3*secondOriginalDualTarget.coeff 30
def secondFiniteActualB8 : DualNumber PencilSource:=8*secondOriginalDualRow.b-3*secondOriginalDualTarget.coeff 29

/-- The exact J8 coefficient of the original mixed high row, and the
literal displacement term written with sign appropriate for the cubic lemma. -/
def secondFiniteActualJ8 : DualNumber PencilSource:=
  8*secondFiniteActualH1+3*(secondFiniteActualA8*secondOriginalDualRow.g+
    secondFiniteActualB8*secondOriginalDualRow.f)-4*secondOriginalDualRow.x*secondFiniteActualH

def secondFiniteActualS8 : DualNumber PencilSource:=
  -(5*(secondFiniteActualA8*secondOriginalDualRow.r+secondFiniteActualB8*secondOriginalDualRow.s))

/-- Original true E3 mixed equation in the physical scalar field, with no
new branch hypothesis beyond the actual original eleven zero rows. -/
theorem secondFinite_actual_mixed_cubic :
    let Y:=secondOriginalDualTarget
    let w:=secondOriginalDualRow
    let e:=w.x*hOf Y (sectionT Y {w with x:=0})
    let Q:=finiteHighQ Y w e
    let V:=finiteHighV Y w e
    let U:=finiteHighU Y w e
    let K0:=(finiteMixedCoeff Y (shiftR0 Q V)).snd
    let K1:=(finiteMixedCoeff Y (shiftR1 Q V U)).snd
    let K2:=(finiteMixedCoeff Y (shiftR2 Q V U)).snd
    let K3:=(finiteMixedCoeff Y (shiftR3 Q V U)).snd
    let x:=secondOriginalEvenRow.x
    let u:=secondOriginalEvenRow.u
    K0+K1*x+K2*x^2+K3*x^3+secondFiniteActualJ8.snd*u-x*secondFiniteActualS8.snd=0:=by
  dsimp only
  let Y:=secondOriginalDualTarget
  let w:=secondOriginalDualRow
  have hy:Centered Y 32:=by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have h6:(secS Y w).coeff 6=0:=congrFun secondOriginalDual_rows_zero (1:Fin 11)
  have h5:(secS Y w).coeff 5=0:=congrFun secondOriginalDual_rows_zero (2:Fin 11)
  have h3:(secS Y w).coeff 3=0:=congrFun secondOriginalDual_rows_zero (3:Fin 11)
  have he:=finiteHighMixed_actual hy w h6 h5 h3
  dsimp only at he
  let e:=w.x*hOf Y (sectionT Y {w with x:=0})
  let Q:=finiteHighQ Y w e
  let V:=finiteHighV Y w e
  let U:=finiteHighU Y w e
  let K0:=finiteMixedCoeff Y (shiftR0 Q V)
  let K1:=finiteMixedCoeff Y (shiftR1 Q V U)
  let K2:=finiteMixedCoeff Y (shiftR2 Q V U)
  let K3:=finiteMixedCoeff Y (shiftR3 Q V U)
  have H:K0+w.x*K1+w.x^2*K2+w.x^3*K3+secondFiniteActualJ8*w.u-w.x*secondFiniteActualS8=0:=by
    unfold K0 K1 K2 K3 secondFiniteActualJ8 secondFiniteActualS8
    unfold secondFiniteActualA8 secondFiniteActualB8 secondFiniteActualH1 secondFiniteActualH secondFiniteActualT
    linear_combination he
  have hx:w.x.snd=0:=secondFiniteActualX_snd_zero
  have hu:w.u.snd=0:=secondFiniteActualU_snd_zero
  have hs:=congrArg TrivSqZeroExt.snd H
  simp only [TrivSqZeroExt.snd_zero,TrivSqZeroExt.snd_add,TrivSqZeroExt.snd_sub,
    show ∀ a b:DualNumber PencilSource,(a*b).snd=a.fst*b.snd+a.snd*b.fst from fun _ _=>rfl,
    show ∀ a b:DualNumber PencilSource,(a*b).fst=a.fst*b.fst from fun _ _=>rfl,
    pow_succ,pow_zero,hx,hu,one_mul,zero_mul,mul_zero,zero_add,add_zero] at hs
  change K0.snd+K1.snd*w.x.fst+K2.snd*w.x.fst^2+K3.snd*w.x.fst^3+
    secondFiniteActualJ8.snd*w.u.fst-w.x.fst*secondFiniteActualS8.snd=0
  linear_combination hs

#print axioms secondFinite_actual_mixed_cubic
end
end MultiplicationBudget.BReflection.Semilinear
