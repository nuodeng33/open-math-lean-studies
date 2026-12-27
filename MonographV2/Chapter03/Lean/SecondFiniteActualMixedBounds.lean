import SecondFiniteActualLowInputs
import SecondFiniteActualEtaAll
import SecondFiniteActualConstantScalar
import SecondFiniteActualReciprocalGradeAnyC
import SecondFiniteActualMixedCubic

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

/-! Literal mixed cubic coefficients have the original actual product scale. -/
theorem secondFinite_actual_mixed_bounds (q:SecondActualPrime) (A B:PencilSource)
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
      (actualSecondHeightOne q).valuation PencilSource B)
    (hs:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.s≤
      (actualSecondHeightOne q).valuation PencilSource A)
    (hr:(actualSecondHeightOne q).valuation PencilSource secondOriginalOddRow.r≤
      (actualSecondHeightOne q).valuation PencilSource B)
    (ht:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.t≤1)
    :
    let V:=(actualSecondHeightOne q).valuation PencilSource
    let Y:=secondOriginalDualTarget
    let w:=secondOriginalDualRow
    let e:=w.x*hOf Y (sectionT Y {w with x:=0})
    let Q:=finiteHighQ Y w e
    let W:=finiteHighV Y w e
    let U:=finiteHighU Y w e
    V (finiteMixedCoeff Y (shiftR0 Q W)).snd≤V A*V B ∧
    V (finiteMixedCoeff Y (shiftR1 Q W U)).snd≤V A*V B ∧
    V (finiteMixedCoeff Y (shiftR2 Q W U)).snd≤V A*V B ∧
    V (finiteMixedCoeff Y (shiftR3 Q W U)).snd≤V A*V B ∧
    V secondFiniteActualJ8.snd≤V A*V B ∧ V secondFiniteActualS8.snd≤V A*V B:=by
  dsimp only
  let V:=(actualSecondHeightOne q).valuation PencilSource
  let g:=secondFiniteValGrade V (V A) (V B) hA
  let w:=secondOriginalDualRow
  let Y:=secondOriginalDualTarget
  let e:=w.x*hOf Y (sectionT Y {w with x:=0})
  let Q:=finiteHighQ Y w e
  let W:=finiteHighV Y w e
  let U:=finiteHighU Y w e
  have hY:g.Good Y:=secondFinite_target_grade q A B hA hLam hB
  have hrat (r:ℚ):g.pure 0 (algebraMap ℚ (DualNumber PencilSource) r):=by
    change (0:DualNumber PencilSource).snd=0 ∧ V (algebraMap ℚ PencilSource r)≤1
    refine ⟨rfl,?_⟩
    rw [←map_algebra_rat (baseEmbedding familyTwo familyTwo_injective) r]
    exact secondAdic_base_le_one q _
  have hrec:g.Good (shiftR0 Q W) ∧ g.Good (shiftR1 Q W U) ∧ g.Good (shiftR2 Q W U) ∧ g.Good (shiftR3 Q W U):=
    secondFinite_actual_reciprocal_grade_any_c q A B hA0 hB0 hA hLam hB ha hb hd hf hg hs hr ht
  have hK (P:(DualNumber PencilSource)[X]) (hP:g.Good P):V (finiteMixedCoeff Y P).snd≤V A*V B:=
    (finiteMixedCoeff_good g hrat hY hP).2
  have hη:=secondFinite_actual_eta_bound q A B hA0 hB0 hA hLam hB ha hb hd hf hg
  have hc0:V (0:PencilSource)≤1:=by rw [map_zero];exact zero_le
  have hinputs:=secondFinite_actual_low_inputs q A B 0 hA hLam hB ha hb hd hf hg hs hr ht hc0 hη
  dsimp only at hinputs
  obtain ⟨ha',hb',hd',hf',hg',ht',hc',hs',hr',he'⟩:=hinputs
  have hnat (n:ℕ):g.pure 0 (n:DualNumber PencilSource):=by
    induction n with
    | zero=>exact g.zero 0
    | succ n ih=>rw [Nat.cast_succ];exact g.add ih g.one
  have ha2:g.pure 2 w.a:=g.period (i:=10) (j:=2) (by decide) (show g.pure 10 w.a from ha')
  have hb1:g.pure 1 w.b:=g.period (i:=9) (j:=1) (by decide) (show g.pure 9 w.b from hb')
  have hy30:g.pure 2 (Y.coeff 30):=g.period (by decide) (hY 30)
  have hy29:g.pure 1 (Y.coeff 29):=g.period (by decide) (hY 29)
  have h8a:g.pure 2 (8*w.a):=g.mul (i:=0) (j:=2) (hnat 8) ha2
  have h3y:g.pure 2 (3*Y.coeff 30):=g.mul (i:=0) (j:=2) (hnat 3) hy30
  have h8b:g.pure 1 (8*w.b):=g.mul (i:=0) (j:=1) (hnat 8) hb1
  have h3w:g.pure 1 (3*Y.coeff 29):=g.mul (i:=0) (j:=1) (hnat 3) hy29
  have hA8:g.pure 2 secondFiniteActualA8:=by
    unfold secondFiniteActualA8
    exact (by simpa only [sub_eq_add_neg] using g.add h8a (g.neg h3y))
  have hB8:g.pure 1 secondFiniteActualB8:=by
    unfold secondFiniteActualB8
    exact (by simpa only [sub_eq_add_neg] using g.add h8b (g.neg h3w))
  have hf2:g.pure 2 w.f:=g.period (i:=6) (j:=2) (by decide) (show g.pure 6 w.f from hf')
  have hg1:g.pure 1 w.g:=g.period (i:=5) (j:=1) (by decide) (show g.pure 5 w.g from hg')
  have hs2:g.pure 2 w.s:=hs'
  have hr1:g.pure 1 w.r:=hr'
  have hAg:g.pure 3 (secondFiniteActualA8*w.g):=g.mul (i:=2) (j:=1) hA8 hg1
  have hBf:g.pure 3 (secondFiniteActualB8*w.f):=g.mul (i:=1) (j:=2) hB8 hf2
  have hAr:g.pure 3 (secondFiniteActualA8*w.r):=g.mul (i:=2) (j:=1) hA8 hr1
  have hBs:g.pure 3 (secondFiniteActualB8*w.s):=g.mul (i:=1) (j:=2) hB8 hs2
  have hsum:g.pure 3 (3*(secondFiniteActualA8*w.g+secondFiniteActualB8*w.f)):=
    g.mul (i:=0) (j:=3) (hnat 3) (g.add hAg hBf)
  have hS:g.pure 3 secondFiniteActualS8:=
    g.neg (g.mul (i:=0) (j:=3) (hnat 5) (g.add hAr hBs))
  have hH1:V secondFiniteActualH1.snd≤V A*V B:=(secondFinite_actual_high_bounds q A B hA hLam hB ha hb hd hf hg).2
  have hx0:w.x.snd=0:=secondFiniteActualX_snd_zero
  have hJ:secondFiniteActualJ8.snd=8*secondFiniteActualH1.snd+
    (3*(secondFiniteActualA8*w.g+secondFiniteActualB8*w.f)).snd-4*(w.x.fst*secondFiniteActualH.snd):=by
    unfold secondFiniteActualJ8
    change 8*secondFiniteActualH1.snd+0*secondFiniteActualH1.fst+_-
      (4*w.x.fst*secondFiniteActualH.snd+(4*w.x.snd+0*w.x.fst)*secondFiniteActualH.fst)=_
    rw [hx0]
    let k:= (3*(secondFiniteActualA8*w.g+secondFiniteActualB8*w.f)).snd
    change 8*secondFiniteActualH1.snd+0*secondFiniteActualH1.fst+k-
      (4*w.x.fst*secondFiniteActualH.snd+(4*0+0*w.x.fst)*secondFiniteActualH.fst)=
       8*secondFiniteActualH1.snd+k-4*(w.x.fst*secondFiniteActualH.snd)
    ring
  have h8u:V (8:PencilSource)=1:=secondAdic_nat_unit q 8 (by decide)
  have h4u:V (4:PencilSource)=1:=secondAdic_nat_unit q 4 (by decide)
  have hH1':V (8*secondFiniteActualH1.snd)≤V A*V B:=by rw [map_mul,h8u,one_mul];exact hH1
  have heta':V (4*(w.x.fst*secondFiniteActualH.snd))≤V A*V B:=by rw [map_mul,h4u,one_mul];exact hη
  have hJ':V secondFiniteActualJ8.snd≤V A*V B:=by
    rw [hJ]
    exact V.map_sub_le (V.map_add_le hH1' hsum.2) heta'
  exact ⟨hK _ hrec.1,hK _ hrec.2.1,hK _ hrec.2.2.1,hK _ hrec.2.2.2,hJ',hS.2⟩

#print axioms secondFinite_actual_mixed_bounds
end
end MultiplicationBudget.BReflection.Semilinear
