import SecondFiniteValuationGrade
import SecondFiniteGradedHigh
import SecondFiniteActualHighRow
import SecondActualHighSign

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

/-- Actual high target is in the four-class valuation grade determined by
the original two scale maxima. No label is set to a numeric constant. -/
theorem secondFinite_target_grade (q:SecondActualPrime) (A B:PencilSource)
    (hA:(actualSecondHeightOne q).valuation PencilSource A≤1)
    (hLam:(actualSecondHeightOne q).valuation PencilSource trueParam≤
      (actualSecondHeightOne q).valuation PencilSource A)
    (hB:1≤(actualSecondHeightOne q).valuation PencilSource B):
    let V:=(actualSecondHeightOne q).valuation PencilSource
    (secondFiniteValGrade V (V A) (V B) hA).Good secondOriginalDualTarget:=by
  dsimp only
  let V:=(actualSecondHeightOne q).valuation PencilSource
  let g:=secondFiniteValGrade V (V A) (V B) hA
  have hy:Centered secondOriginalDualTarget 32:=by rw [←secondOriginalDual_target_eq];exact AffineB.F_top _
  change g.Good secondOriginalDualTarget
  intro j
  by_cases hj:j<31
  · let k:Fin 31:=⟨j,hj⟩
    have he:secondOriginalDualTarget.coeff j=secondDualTargetLabels secondOriginalTargetLabels k:=by
      change secondOriginalDualTarget.coeff k.val=_
      simp only [secondOriginalDualTarget,NormalB.target,coeff_add,coeff_X_pow,
        NormalB.series_get,show ¬ k.val=32 by omega,ite_false,zero_add]
    rw [he]
    change finiteValColor V (V A) (V B) j (secondDualTargetLabels secondOriginalTargetLabels k)
    have hv:=secondAdic_target_exact q k
    change V (secondOriginalTargetLabels k)=V trueParam^(k.val/2%2) at hv
    have hcases:j%4=0∨j%4=1∨j%4=2∨j%4=3:=by omega
    rcases hcases with hm|hm|hm|hm
    · have hp:k.val%2=0:=by dsimp [k];omega
      have hw:k.val/2%2=0:=by dsimp [k];omega
      rw [hw,pow_zero] at hv
      simp only [finiteValColor,hm,secondDualTargetLabels,hp]
      exact ⟨rfl,hv.le⟩
    · have hp:k.val%2≠0:=by dsimp [k];omega
      have hw:k.val/2%2=0:=by dsimp [k];omega
      rw [hw,pow_zero] at hv
      simp only [finiteValColor,hm,secondDualTargetLabels,hp]
      exact ⟨rfl,hv.le.trans hB⟩
    · have hp:k.val%2=0:=by dsimp [k];omega
      have hw:k.val/2%2=1:=by dsimp [k];omega
      rw [hw,pow_one] at hv
      simp only [finiteValColor,hm,secondDualTargetLabels,hp]
      exact ⟨rfl,hv.le.trans hLam⟩
    · have hp:k.val%2≠0:=by dsimp [k];omega
      have hw:k.val/2%2=1:=by dsimp [k];omega
      rw [hw,pow_one] at hv
      simp only [finiteValColor,hm,secondDualTargetLabels,hp]
      refine ⟨rfl,hv.le.trans (hLam.trans ?_)⟩
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hB (show 0≤V A from zero_le)
  · by_cases hi:j=31
    · subst j;rw [show secondOriginalDualTarget.coeff 31=0 from hy.prev (by decide)]
      exact g.zero _
    · by_cases h32:j=32
      · subst j;rw [hy.top];exact g.period (by decide) g.one
      · rw [coeff_eq_zero_of_natDegree_lt (by rw [hy.degree];omega)]
        exact g.zero _

/-- Actual original high h0/h1 lie within the product scale. The input
bounds are precisely the original five high-slot bounds, to be discharged
by the direction maxima and high-integral branch. The proof uses the
original monic section and no formal coefficient approximation. -/
theorem secondFinite_actual_high_bounds (q:SecondActualPrime) (A B:PencilSource)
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
    V secondFiniteActualH0.snd≤V A*V B ∧ V secondFiniteActualH1.snd≤V A*V B:=by
  dsimp only
  let V:=(actualSecondHeightOne q).valuation PencilSource
  let g:=secondFiniteValGrade V (V A) (V B) hA
  let w:RowInput (DualNumber PencilSource):={secondOriginalDualRow with x:=0}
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
  have h:=finite_high_section_mixed g hrat hy hY w hca hcb hcd hcf hcg rfl
  change finiteValColor V (V A) (V B) 3 secondFiniteActualH0 ∧
    finiteValColor V (V A) (V B) 3 secondFiniteActualH1 at h
  change V secondFiniteActualH0.snd≤V A*V B ∧ V secondFiniteActualH1.snd≤V A*V B
  exact ⟨h.1.2,h.2.2⟩

#print axioms secondFinite_target_grade
#print axioms secondFinite_actual_high_bounds
end
end MultiplicationBudget.BReflection.Semilinear
