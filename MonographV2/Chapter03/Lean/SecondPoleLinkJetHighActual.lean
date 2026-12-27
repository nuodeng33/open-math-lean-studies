import SecondPoleLinkJetTower
import SecondPoleLinkRows
import SecondFiniteActualHighProjection
import SecondFiniteBiJetRowConsumer

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


def secondDividedRow (p : PencilSource) : RowInput (DualNumber PencilSource) :=
  {secondOriginalDualRow with x:=0,u:=0,c:=0,s:=⟨secondOriginalEvenRow.s/p,0⟩,r:=⟨0,secondOriginalOddRow.r/p⟩}

theorem second_actual_line (p : PencilSource) (hp : p≠0) :
    let z := secondOriginalEvenRow
    pairedLine (secondDividedRow p) (jetBase p) (jetBase (z.x/p)) (jetBase ((z.u-2*z.t)/p))=
      {secondOriginalDualRow with c:=0} := by
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let w := secondOriginalDualRow
  obtain ⟨_,_,_,_,_,hx,ht,hu,_,hs,hr⟩ := second_original_colors
  change w.x.snd=0 at hx
  change w.t.snd=0 at ht
  change w.u.snd=0 at hu
  change w.s.snd=0 at hs
  change w.r.fst=0 at hr
  dsimp only
  apply rowInput_ext
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · apply TrivSqZeroExt.ext
    · change p*(z.x/p)=z.x
      rw [mul_div_cancel₀ _ hp]
    change p*0+0*(z.x/p)=w.x.snd
    rw [hx,mul_zero,zero_mul,add_zero]
  · rfl
  · apply TrivSqZeroExt.ext
    · change 2*z.t+p*((z.u-2*z.t)/p)=z.u
      rw [mul_div_cancel₀ _ hp]
      ring
    change 2*w.t.snd+0*z.t+(p*0+0*((z.u-2*z.t)/p))=w.u.snd
    rw [ht,hu];ring
  · rfl
  · apply TrivSqZeroExt.ext
    · change p*(z.s/p)=z.s
      rw [mul_div_cancel₀ _ hp]
    change p*0+0*(z.s/p)=w.s.snd
    rw [hs,mul_zero,zero_mul,add_zero]
  apply TrivSqZeroExt.ext
  · change p*0=w.r.fst
    rw [hr,mul_zero]
  change p*(u.r/p)+0*0=u.r
  rw [mul_div_cancel₀ _ hp,zero_mul,add_zero]

theorem second_actual_paired (p : PencilSource) (hp : p≠0)
    (hc : secondOriginalEvenRow.c≠0) (i : Fin 7) :
    let z := secondOriginalEvenRow
    let w := pairedLine (secondDividedRow p) (jetBase p) (jetBase (z.x/p))
      (jetBase ((z.u-2*z.t)/p))
    (finiteConstantPaired secondOriginalDualTarget w (jetBase p*jetBase (z.c⁻¹/p))).coeff
      (finiteLowDegree i)=0 := by
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let z := secondOriginalEvenRow
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have he : jetBase p*jetBase (z.c⁻¹/p)*w.c=1 := by
    obtain ⟨_,_,_,_,_,_,_,_,hc',_,_⟩ := second_original_colors
    apply TrivSqZeroExt.ext
    · change p*(z.c⁻¹/p)*z.c=1
      rw [mul_div_cancel₀ _ hp,inv_mul_cancel₀ hc]
    change p*(z.c⁻¹/p)*w.c.snd+(p*0+0*(z.c⁻¹/p))*z.c=0
    rw [show w.c.snd=0 from hc'];ring
  dsimp only
  rw [second_actual_line p hp]
  change (finiteConstantPaired Y w (jetBase p*jetBase (z.c⁻¹/p))).coeff (finiteLowDegree i)=0
  have hj : 4<finiteLowDegree i ∨ finiteLowDegree i=3 := by fin_cases i <;> decide
  apply finiteConstantPaired_actual hy w _ he _ hj
  · fin_cases i
    · exact congrFun secondOriginalDual_rows_zero (4:Fin 11)
    · exact congrFun secondOriginalDual_rows_zero (5:Fin 11)
    · exact congrFun secondOriginalDual_rows_zero (6:Fin 11)
    · exact congrFun secondOriginalDual_rows_zero (7:Fin 11)
    · exact congrFun secondOriginalDual_rows_zero (8:Fin 11)
    · exact congrFun secondOriginalDual_rows_zero (9:Fin 11)
    exact congrFun secondOriginalDual_rows_zero (10:Fin 11)
  have h (i : Fin 7) (hi : 8≤finiteLowDegree i) : (secS Y w).coeff (finiteLowDegree i)=0 :=
    coeff_eq_zero_of_natDegree_lt ((secS_bound hy w).trans_le hi)
  fin_cases i
  · exact h 0 (by decide)
  · exact h 1 (by decide)
  · exact h 2 (by decide)
  · exact congrFun secondOriginalDual_rows_zero (0:Fin 11)
  · exact congrFun secondOriginalDual_rows_zero (1:Fin 11)
  · exact congrFun secondOriginalDual_rows_zero (2:Fin 11)
  exact congrFun secondOriginalDual_rows_zero (3:Fin 11)

#print axioms secondDividedRow
#print axioms second_actual_line
#print axioms second_actual_paired



open MF25.ReflectionSixthPacket.RatJet

/-- The physical high projection also works at divided low rows.
The lifted inputs have the same a,b,d,f,g and the same target. -/
theorem second_divided_high (q:SecondActualPrime) (A B p:PencilSource)
    (hA0:A≠0) (hB0:B≠0)
    (hA:(actualSecondHeightOne q).valuation PencilSource A<1)
    (y:Fin 31→SecondFiniteInteger q) (u:Fin 10→SecondFiniteInteger q)
    (hy:∀ j:Fin 31,finiteDualScaleMap (eval₂RingHom (SecondFiniteInteger q).toSubring.subtype A) B
      (finiteScaleMonomial j.val (y j))=secondDualTargetLabels secondOriginalTargetLabels j)
    (hu:∀ j:Fin 10,finiteDualScaleMap (eval₂RingHom (SecondFiniteInteger q).toSubring.subtype A) B
        (finiteScaleMonomial (finiteLowFieldColor j) (u j))=finiteLowFieldValues (secondDividedRow p) 0 j)
    (i:Fin 3):
    let I:=SecondFiniteInteger q
    let E:=SecondFiniteResidue q
    letI : Algebra ℚ E:=((secondFiniteResidueConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
    let ρ:=IsLocalRing.residue I
    ∃ v:I,(v:PencilSource)=((![secondFiniteActualH0,secondFiniteActualH1,secondFiniteActualH] :Fin 3→DualNumber PencilSource) i).snd/(A*B) ∧
      ρ v=finiteScalePick 3 (finiteHighTriple (NormalB.target (fun j=>finiteJetMonomial j.val (ρ (y j)))) (finiteLowRowJet (ρ∘u)) i):=by
  dsimp only
  let V:=(actualSecondHeightOne q).valuation PencilSource
  let I:=SecondFiniteInteger q
  let E:=SecondFiniteResidue q
  let _ : Algebra ℚ I:=((secondFiniteIntegralConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
  let _ : Algebra ℚ E:=((secondFiniteResidueConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
  let ι : I →+* PencilSource:=I.toSubring.subtype
  let aI:I:=⟨A,hA.le⟩
  let ρ:=IsLocalRing.residue I
  let φ:=finiteDualScaleMap (eval₂RingHom ι A) B
  let ψ:=finiteDualScaleMap (finiteScaleJet ρ) 1
  let Ylift:=NormalB.target (fun j=>finiteScaleMonomial j.val (y j))
  let wlift:=finiteLowRowMonomial u
  let Y:=secondOriginalDualTarget
  let w:=secondDividedRow p
  have haI:aI≠0:=by intro h;apply hA0;exact congrArg Subtype.val h
  have hρ:ρ aI=0:=Ideal.Quotient.eq_zero_iff_mem.mpr ((V.mem_maximalIdeal_iff).2 hA)
  have hYM:Ylift.map φ=Y:=by
    unfold Ylift Y secondOriginalDualTarget
    rw [NormalB.target_map]
    congr 1
    exact funext hy
  have hwM:mapRowInput φ wlift={w with x:=0,u:=0}:=finiteLowRow_actual_map φ w 0 u hu
  have hylc:Centered Ylift 32:=NormalB.target_top _
  let g:=finiteScaleGrade (D:=I)
  have hrat (r:ℚ):g.pure 0 (algebraMap ℚ (DualNumber I[X]) r):=by
    change (0:I[X])=0 ∧ True
    exact ⟨rfl,trivial⟩
  have hgood:g.pure 3 (finiteHighTriple Ylift wlift i):=
    finiteHighTriple_good g hrat hylc (finiteScaleTarget_good y) wlift
      (finiteScaleMonomial_good 10 (u 0)) (finiteScaleMonomial_good 9 (u 1))
      (finiteScaleMonomial_good 8 (u 2)) (finiteScaleMonomial_good 6 (u 3))
      (finiteScaleMonomial_good 5 (u 4)) i
  obtain ⟨v,hv,hres⟩:=finiteScaleJet_mixed_coordinate ι (Subring.subtype_injective _) ρ aI haI hρ B hB0
    (finiteHighTriple Ylift wlift i) hgood
  have hv':ι v=(φ (finiteHighTriple Ylift wlift i)).snd/(A*B):=hv
  have hphysical : finiteHighTriple Y {w with x:=0,u:=0} i=
      (![secondFiniteActualH0,secondFiniteActualH1,secondFiniteActualH] :Fin 3→DualNumber PencilSource) i := by
    rw [←secondFinite_physical_high_triple]
    fin_cases i <;> rfl
  rw [finiteHighTriple_map φ hylc,hYM,hwM,hphysical] at hv'
  have hr':ρ v=finiteScalePick 3 (ψ (finiteHighTriple Ylift wlift i)):=hres
  have hmap:=finiteHighTriple_map (R:=DualNumber I[X]) (S:=DualNumber (DualNumber E)) ψ hylc wlift i
  rw [hmap,
    show Ylift.map ψ=NormalB.target (fun l=>finiteJetMonomial l.val (ρ (y l))) from finiteScaleTarget_jet ρ y,
    show mapRowInput ψ wlift=finiteLowRowJet (ρ∘u) from finiteLowRow_jet ρ u] at hr'
  exact ⟨v,hv',hr'⟩



theorem second_high_small_rows (q : SecondActualPrime) (A B p : PencilSource)
    (ha : A≠0) (hb : B≠0) (hA : secondV q A<1)
    (y : Fin 31→SecondFiniteInteger q) (u : Fin 10→SecondFiniteInteger q)
    (hy : ∀ j : Fin 31, finiteDualScaleMap (eval₂RingHom (SecondFiniteInteger q).toSubring.subtype A) B
      (finiteScaleMonomial j.val (y j))=secondDualTargetLabels secondOriginalTargetLabels j)
    (hu : ∀ j : Fin 10, finiteDualScaleMap (eval₂RingHom (SecondFiniteInteger q).toSubring.subtype A) B
      (finiteScaleMonomial (finiteLowFieldColor j) (u j))=finiteLowFieldValues (secondDividedRow p) 0 j)
    (hH : secondV q secondFiniteActualH.snd<secondV q A*secondV q B)
    (hJ : secondV q secondFiniteActualH1.snd<secondV q A*secondV q B) :
    let I := SecondFiniteInteger q
    let E := SecondFiniteResidue q
    letI : Algebra ℚ E := ((secondFiniteResidueConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
    let ρ := IsLocalRing.residue I
    ∀ x d : E, evalR 41 (biChartAssignment (ρ ∘ y) (ρ ∘ u) x d) biProjectedRow2=0 ∧
      evalR 41 (biChartAssignment (ρ ∘ y) (ρ ∘ u) x d) biProjectedRow1=0 := by
  let v := secondV q
  let I := SecondFiniteInteger q
  let E := SecondFiniteResidue q
  let _ : Algebra ℚ E := ((secondFiniteResidueConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
  let ρ := IsLocalRing.residue I
  have hp := mul_pos (pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr ha))
    (pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr hb))
  dsimp only
  intro x d
  let z := biChartAssignment (ρ ∘ y) (ρ ∘ u) x d
  have aux (i : Fin 3)
      (hi : v ((![secondFiniteActualH0,secondFiniteActualH1,secondFiniteActualH] : Fin 3→DualNumber PencilSource) i).snd<
        v A*v B) :
      evalR 41 z ((![biProjectedRow0,biProjectedRow1,biProjectedRow2] : Fin 3→RP) i)=0 := by
    obtain ⟨t,ht,hr⟩ := second_divided_high q A B p ha hb hA y u hy hu i
    have hz : ρ t=0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply v.mem_maximalIdeal_iff.mpr
      rw [ht,map_div₀,map_mul,div_lt_one₀ hp]
      exact hi
    rw [biActualHighSelected,show biScalarLabels z=ρ ∘ y from biChartAssignment_labels _ _ _ _,
      show biScalarFields z=ρ ∘ u from biChartAssignment_fields _ _ _ _]
    exact hr.symm.trans hz
  exact ⟨aux 2 hH,aux 1 hJ⟩

#print axioms second_divided_high
#print axioms second_high_small_rows

end
end MultiplicationBudget.BReflection.Semilinear
