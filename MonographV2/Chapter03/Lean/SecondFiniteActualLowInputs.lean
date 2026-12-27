import SecondFiniteActualLowGrade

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

/-- The already verified valuation-grade proof on the exact original low
program, exposing its true normalized input coordinates for the physical
scale-polynomial lift. This is the same proof body and source fields as
SecondFiniteActualLowGrade, with the actual input constraints returned. -/
theorem secondFinite_actual_low_inputs (q:SecondActualPrime) (A B c:PencilSource)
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
    (hc:(actualSecondHeightOne q).valuation PencilSource c≤1)
    (he:(actualSecondHeightOne q).valuation PencilSource
      (secondOriginalEvenRow.x*secondFiniteActualH.snd)≤
      (actualSecondHeightOne q).valuation PencilSource A*
      (actualSecondHeightOne q).valuation PencilSource B)
    :
    let V:=(actualSecondHeightOne q).valuation PencilSource
    let w:RowInput (DualNumber PencilSource):={secondOriginalDualRow with c:=⟨c,0⟩}
    let e:=w.x*hOf secondOriginalDualTarget (sectionT secondOriginalDualTarget {w with x:=0})
    finiteValColor V (V A) (V B) 10 w.a ∧ finiteValColor V (V A) (V B) 9 w.b ∧
    finiteValColor V (V A) (V B) 8 w.d ∧ finiteValColor V (V A) (V B) 6 w.f ∧
    finiteValColor V (V A) (V B) 5 w.g ∧ finiteValColor V (V A) (V B) 0 w.t ∧
    finiteValColor V (V A) (V B) 0 w.c ∧ finiteValColor V (V A) (V B) 2 w.s ∧
    finiteValColor V (V A) (V B) 1 w.r ∧ finiteValColor V (V A) (V B) 3 e:=by
  dsimp only
  let V:=(actualSecondHeightOne q).valuation PencilSource
  let g:=secondFiniteValGrade V (V A) (V B) hA
  let w:RowInput (DualNumber PencilSource):={secondOriginalDualRow with c:=⟨c,0⟩}
  let z:RowInput (DualNumber PencilSource):={w with x:=0}
  have hY:g.Good secondOriginalDualTarget:=secondFinite_target_grade q A B hA hLam hB
  have hy:Centered secondOriginalDualTarget 32:=by rw [←secondOriginalDual_target_eq];exact AffineB.F_top _
  have hrat (r:ℚ):g.pure 0 (algebraMap ℚ (DualNumber PencilSource) r):=by
    change (0:DualNumber PencilSource).snd=0 ∧ V (algebraMap ℚ PencilSource r)≤1
    refine ⟨rfl,?_⟩
    rw [←map_algebra_rat (baseEmbedding familyTwo familyTwo_injective) r]
    exact secondAdic_base_le_one q _
  have hD:=good_twelfth (secondDualGrade (fractionSign P31)) actual_secondDual_aligned
  have hL:=actual_secondDivisions_graded
  dsimp only at hL
  have hca:g.pure 10 w.a:=by
    change w.a.snd=0 ∧ V w.a.fst≤V A
    refine ⟨?_,ha⟩
    change ((AffineB.twelfth secondOriginalDualSource).coeff 10).snd=0
    exact (hD 10).1
  have hcb:g.pure 9 w.b:=by
    change w.b.fst=0 ∧ V w.b.snd≤V B
    refine ⟨?_,hb⟩
    change ((AffineB.twelfth secondOriginalDualSource).coeff 9).fst=0
    exact (hD 9).1
  have hcd:g.pure 8 w.d:=by
    change w.d.snd=0 ∧ V w.d.fst≤1
    refine ⟨?_,hd⟩
    change ((AffineB.twelfth secondOriginalDualSource).coeff 8).snd=0
    exact (hD 8).1
  have hcf:g.pure 6 w.f:=by
    change w.f.snd=0 ∧ V w.f.fst≤V A
    refine ⟨?_,hf⟩
    change ((lOf (AffineB.F secondOriginalDualSource)
      (AffineB.twelfth secondOriginalDualSource)).coeff 6).snd=0
    exact (hL.2.2.1 6).1
  have hcg:g.pure 5 w.g:=by
    change w.g.fst=0 ∧ V w.g.snd≤V B
    refine ⟨?_,hg⟩
    change ((lOf (AffineB.F secondOriginalDualSource)
      (AffineB.twelfth secondOriginalDualSource)).coeff 5).fst=0
    exact (hL.2.2.1 5).1
  have hct:g.pure 0 w.t:=by
    change w.t.snd=0 ∧ V w.t.fst≤1
    refine ⟨?_,ht⟩
    change ((AffineB.twelfth secondOriginalDualSource).coeff 4).snd=0
    exact (hD 4).1
  have hcc:g.pure 0 w.c:=⟨rfl,hc⟩
  have hcs:g.pure 2 w.s:=by
    change w.s.snd=0 ∧ V w.s.fst≤V A
    refine ⟨?_,hs⟩
    let p:=pOf (AffineB.F secondOriginalDualSource) (AffineB.twelfth secondOriginalDualSource)
    change (half (-(p.coeff 10))).snd=0
    have hp:(p.coeff 10).snd=0:=(hL.2.2.2 10).1
    unfold half
    change (algebraMap ℚ PencilSource (1/2))*(-(p.coeff 10).snd)+0*(-(p.coeff 10).fst)=0
    rw [hp];ring
  have hcr:g.pure 1 w.r:=by
    change w.r.fst=0 ∧ V w.r.snd≤V B
    refine ⟨?_,hr⟩
    let p:=pOf (AffineB.F secondOriginalDualSource) (AffineB.twelfth secondOriginalDualSource)
    let v:=vOf (AffineB.F secondOriginalDualSource) (AffineB.twelfth secondOriginalDualSource)
    change (half (v.coeff 6*p.coeff 11-p.coeff 9)).fst=0
    have hp11:(p.coeff 11).fst=0:=(hL.2.2.2 11).1
    have hp9:(p.coeff 9).fst=0:=(hL.2.2.2 9).1
    unfold half
    change (algebraMap ℚ PencilSource (1/2))*((v.coeff 6).fst*(p.coeff 11).fst-(p.coeff 9).fst)=0
    rw [hp11,hp9];ring
  let T:=sectionT secondOriginalDualTarget z
  let h:=hOf secondOriginalDualTarget T
  have hT0:g.Good T:=finite_high_section_zero_good g hrat hy hY z hca hcb hcd hcf hcg rfl
  have hdp:=finite_high_graded_div g hy (section_center secondOriginalDualTarget z) hY hT0
  have hp31:g.pure 3 ((vOf secondOriginalDualTarget T).coeff 6*(wOf secondOriginalDualTarget T).coeff 1):=
    g.period (by decide) (g.mul (hdp.1 6) (hdp.2.2.1 1))
  have hp32:g.pure 3 ((vOf secondOriginalDualTarget T).coeff 5*(wOf secondOriginalDualTarget T).coeff 2):=
    g.period (by decide) (g.mul (hdp.1 5) (hdp.2.2.1 2))
  have hp33:g.pure 3 ((wOf secondOriginalDualTarget T).coeff 2*(wOf secondOriginalDualTarget T).coeff 1):=
    g.mul (hdp.2.2.1 2) (hdp.2.2.1 1)
  have hh:g.pure 3 h:=by
    unfold h hOf
    simpa only [sub_eq_add_neg,two_mul,add_mul] using
      g.add (g.add (g.add (hdp.1 3) (g.neg hp31)) (g.neg hp32)) (g.add hp33 hp33)
  have hh0:h.fst=0:=hh.1
  have hH:3*h=secondFiniteActualH:=by
    have J:=(actual_second_H_constant hy z).2.2.2.2
    exact J
  have hsnd:3*h.snd=secondFiniteActualH.snd:=by
    have J:=congrArg TrivSqZeroExt.snd hH
    change 3*h.snd+0*h.fst=secondFiniteActualH.snd at J
    simpa only [zero_mul,add_zero] using J
  have heta:g.pure 3 (w.x*h):=by
    change (w.x*h).fst=0 ∧ V (w.x*h).snd≤V A*V B
    constructor
    · change w.x.fst*h.fst=0
      rw [hh0,mul_zero]
    · have hE:3*(w.x*h).snd=secondOriginalEvenRow.x*secondFiniteActualH.snd:=by
        change 3*(w.x.fst*h.snd+w.x.snd*h.fst)=_
        rw [show w.x.snd=0 from secondFiniteActualX_snd_zero,zero_mul,add_zero]
        change 3*(secondOriginalEvenRow.x*h.snd)=_
        rw [←hsnd];ring
      have h3:V (3:PencilSource)=1:=secondAdic_nat_unit q 3 (by decide)
      rw [←hE,map_mul] at he
      change V (3:PencilSource)*V (w.x*h).snd≤V A*V B at he
      rw [h3,one_mul] at he
      exact he
  exact ⟨hca,hcb,hcd,hcf,hcg,hct,hcc,hcs,hcr,heta⟩

#print axioms secondFinite_actual_low_inputs
end
end MultiplicationBudget.BReflection.Semilinear
