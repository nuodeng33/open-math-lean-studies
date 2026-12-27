import SecondFiniteActualHighBounds
import SecondFinitePoleValuation
import SecondActualMixedTop

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
  MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB IsDedekindDomain
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

local instance : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance : Module.IsTorsionFree PencilBase PencilSource := .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance : IsDedekindDomain C₂ := IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance : IsFractionRing C₂ PencilSource := integralClosure.isFractionRing_of_finite_extension PencilField PencilSource
local instance : Algebra ℚ (DualNumber PencilSource):=secondDualRatAlgebra PencilSource

/-- Original H coefficient is within both true direction scales, without
any assumption on x, c or u. This is the literal original H expression. -/
theorem secondFinite_actual_H_bound (q:SecondActualPrime) (A B:PencilSource)
    (hA:(actualSecondHeightOne q).valuation PencilSource A≤1)
    (hLam:(actualSecondHeightOne q).valuation PencilSource trueParam≤
      (actualSecondHeightOne q).valuation PencilSource A)
    (hB:1≤(actualSecondHeightOne q).valuation PencilSource B)
    (ha:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.a≤
      (actualSecondHeightOne q).valuation PencilSource A)
    (hb:(actualSecondHeightOne q).valuation PencilSource secondOriginalOddRow.b≤
      (actualSecondHeightOne q).valuation PencilSource B):
    let V:=(actualSecondHeightOne q).valuation PencilSource
    V secondFiniteActualH.snd≤V A*V B:=by
  dsimp only
  let V:=(actualSecondHeightOne q).valuation PencilSource
  let g:=secondFiniteValGrade V (V A) (V B) hA
  let w:=secondOriginalDualRow
  let Y:=secondOriginalDualTarget
  have hY:g.Good Y:=secondFinite_target_grade q A B hA hLam hB
  have hD:=good_twelfth (secondDualGrade (fractionSign P31)) actual_secondDual_aligned
  have ha':g.pure 2 w.a:=by
    change w.a.snd=0 ∧ V w.a.fst≤V A
    exact ⟨(hD 10).1,ha⟩
  have hb':g.pure 1 w.b:=by
    change w.b.fst=0 ∧ V w.b.snd≤V B
    exact ⟨(hD 9).1,hb⟩
  have h29:g.pure 1 (Y.coeff 29):=g.period (by decide) (hY 29)
  have h30:g.pure 2 (Y.coeff 30):=g.period (by decide) (hY 30)
  have h27:g.pure 3 (Y.coeff 27):=g.period (by decide) (hY 27)
  have hnat (n:ℕ):g.pure 0 (n:DualNumber PencilSource):=by
    induction n with
    | zero=>exact g.zero 0
    | succ n ih=>rw [Nat.cast_succ];exact g.add ih g.one
  have h120:g.pure 0 (120:DualNumber PencilSource):=hnat 120
  have h45:g.pure 0 (45:DualNumber PencilSource):=hnat 45
  have h16:g.pure 0 (16:DualNumber PencilSource):=hnat 16
  have h1:g.pure 3 (120*(w.a*w.b)):=g.mul h120 (g.mul ha' hb')
  have h2a:g.pure 3 (w.a*Y.coeff 29):=g.mul ha' h29
  have h2b:g.pure 3 (w.b*Y.coeff 30):=g.mul hb' h30
  have h2:g.pure 3 (45*(w.a*Y.coeff 29+w.b*Y.coeff 30)):=
    g.mul h45 (g.add h2a h2b)
  have h3:g.pure 3 (16*(Y.coeff 30*Y.coeff 29)):=g.mul h16 (g.mul h30 h29)
  have HH:g.pure 3 secondFiniteActualH:=by
    unfold secondFiniteActualH
    change g.pure 3 (120*w.a*w.b-45*(w.a*Y.coeff 29+w.b*Y.coeff 30)+16*Y.coeff 30*Y.coeff 29+Y.coeff 27)
    simpa only [sub_eq_add_neg,mul_assoc] using g.add (g.add (g.add h1 (g.neg h2)) h3) h27
  exact HH.2

/-- Both finite-x and polar-x branches have bounded original eta under the
same arbitrary realized direction scale. This closes the raw eta input of
the exact low-grade constant and finite consumers. -/
theorem secondFinite_actual_eta_bound (q:SecondActualPrime) (A B:PencilSource)
    (hA0:A≠0) (hB0:B≠0)
    (hA:(actualSecondHeightOne q).valuation PencilSource A≤1)
    (hLam:(actualSecondHeightOne q).valuation PencilSource trueParam≤
      (actualSecondHeightOne q).valuation PencilSource A)
    (hB:1≤(actualSecondHeightOne q).valuation PencilSource B)
    (ha:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.a≤
      (actualSecondHeightOne q).valuation PencilSource A)
    (hb:(actualSecondHeightOne q).valuation PencilSource secondOriginalOddRow.b≤
      (actualSecondHeightOne q).valuation PencilSource B)
    (hd:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.d≤1)
    (hf:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.f≤
      (actualSecondHeightOne q).valuation PencilSource A)
    (hg:(actualSecondHeightOne q).valuation PencilSource secondOriginalOddRow.g≤
      (actualSecondHeightOne q).valuation PencilSource B):
    let V:=(actualSecondHeightOne q).valuation PencilSource
    V (secondOriginalEvenRow.x*secondFiniteActualH.snd)≤V A*V B:=by
  dsimp only
  let V:=(actualSecondHeightOne q).valuation PencilSource
  by_cases hx:V secondOriginalEvenRow.x≤1
  · have HH:=secondFinite_actual_H_bound q A B hA hLam hB ha hb
    rw [map_mul]
    simpa only [one_mul] using mul_le_mul hx HH zero_le zero_le
  · have hxp:1<V secondOriginalEvenRow.x:=lt_of_not_ge hx
    obtain ⟨h0,h1⟩:=secondFinite_actual_high_bounds q A B hA hLam hB ha hb hd hf hg
    have h0':V (secondFiniteActualH0.snd/(A*B))≤1:=by
      rw [map_div₀,map_mul];exact div_le_one_of_le₀ h0 zero_le
    have h1':V (secondFiniteActualH1.snd/(A*B))≤1:=by
      rw [map_div₀,map_mul];exact div_le_one_of_le₀ h1 zero_le
    have h6:V (6:PencilSource)≤1:=(secondAdic_nat_unit q 6 (by decide)).le
    have he:=(second_finite_pole_eta V secondOriginalEvenRow.x secondFiniteActualH.snd
      secondFiniteActualH0.snd secondFiniteActualH1.snd (A*B) (mul_ne_zero hA0 hB0) hxp h6 h0' h1'
      secondFiniteActual_high_zero).1
    rw [map_div₀,show V (A*B)=V A*V B from map_mul V A B] at he
    have hpos:0<V A*V B:=mul_pos (pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).2 hA0))
      (pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).2 hB0))
    exact (div_le_one₀ hpos).mp he

#print axioms secondFinite_actual_H_bound
#print axioms secondFinite_actual_eta_bound
end
end MultiplicationBudget.BReflection.Semilinear
