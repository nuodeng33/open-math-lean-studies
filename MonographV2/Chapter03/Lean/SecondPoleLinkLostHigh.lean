import SecondPoleLinkPrime
import SecondPoleLinkRows
import SecondPoleLinkCoordinates
import SecondFiniteActualHighProjection
import SecondFiniteActualLostLabels
import SecondFiniteActualEtaAll
import SecondFiniteActualLowInputs
import SecondFiniteBiJetRowConsumer
import SecondFiniteLostInputRows

/-! Both directions lost at a constant pole. The slot c is replaced only
in the high readouts, which by definition do not use it. In particular
no putative integral lift of the polar c is used. -/
namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 1800000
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

open MF25.ReflectionSixthPacket.RatJet
local instance (T : Type) [CommRing T] [Algebra ℚ T] : Algebra ℚ (DualNumber T) :=
  secondDualRatAlgebra T
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

def secondLostControl (q : SecondActualPrime) (A B : PencilSource) : Prop :=
  let V := secondV q
  let α := actualSecondShiftedA
  let β := secondFiniteShiftedB
  let f := secondOriginalEvenRow.f
  let g := secondOriginalOddRow.g
  (V f=V A → V g=V B → V α=V A ∧ V β=V B) ∧
  (V α=V A → V β=V B → V secondFiniteActualH1.snd < V A*V B → V f=V A ∧ V g=V B)

theorem second_lost_high_exclusion (q : SecondActualPrime) (A B : PencilSource)
    (ha0 : A ≠ 0) (hb0 : B ≠ 0)
    (has : secondV q A < 1) (haParam : secondV q trueParam < secondV q A)
    (hbl : 1 < secondV q B)
    (ha : secondV q secondOriginalEvenRow.a ≤ secondV q A)
    (hb : secondV q secondOriginalOddRow.b ≤ secondV q B)
    (hd : secondV q secondOriginalEvenRow.d ≤ 1)
    (hf : secondV q secondOriginalEvenRow.f ≤ secondV q A)
    (hg : secondV q secondOriginalOddRow.g ≤ secondV q B)
    (h₀ : secondV q secondFiniteActualH0.snd < secondV q A*secondV q B)
    : secondLostControl q A B := by
  let V := secondV q
  let I := SecondFiniteInteger q
  let E := SecondFiniteResidue q
  let _ : Algebra ℚ I := ((secondFiniteIntegralConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
  let _ : Algebra ℚ E := ((secondFiniteResidueConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
  let ι : I →+* PencilSource := I.toSubring.subtype
  let ρ := IsLocalRing.residue I
  let φ := finiteDualScaleMap (eval₂RingHom ι A) B
  let ψ := finiteDualScaleMap (finiteScaleJet ρ) 1
  -- finiteHighTriple depends only on a, b, d, f, g. Fill the other
  -- coordinates with zero before scaling, including a possible pole t.
  let x : RowInput (DualNumber PencilSource) := {secondOriginalDualRow with t:=0,c:=0,s:=0,r:=0}
  let Y := secondOriginalDualTarget
  let e : DualNumber PencilSource := 0
  have hY := secondFinite_target_grade q A B has.le haParam.le hbl.le
  let G := secondFiniteValGrade V (V A) (V B) has.le
  obtain ⟨hα₀,hβ₀,hδ₀,hf₀,hg₀,_⟩ := second_original_colors
  have h0 : G.pure 10 x.a := ⟨hα₀,ha⟩
  have h1 : G.pure 9 x.b := ⟨hβ₀,hb⟩
  have h2 : G.pure 8 x.d := ⟨hδ₀,hd⟩
  have h3 : G.pure 6 x.f := ⟨hf₀,hf⟩
  have h4 : G.pure 5 x.g := ⟨hg₀,hg⟩
  have liftY (j : Fin 31) : ∃ y : I, φ (finiteScaleMonomial j.val y) =
      secondDualTargetLabels secondOriginalTargetLabels j := by
    have hj := hY j.val
    change finiteValColor V (V A) (V B) j.val (Y.coeff j.val) at hj
    have h : Y.coeff j.val=secondDualTargetLabels secondOriginalTargetLabels j := by
      simp only [Y,secondOriginalDualTarget,NormalB.target,coeff_add,coeff_X_pow,NormalB.series_get,
        show ¬j.val=32 by omega,ite_false,zero_add]
    rw [h] at hj
    exact finiteScaleMonomial_lift V A B ha0 hb0 j.val _ hj
  have liftU (j : Fin 10) : ∃ u : I, φ (finiteScaleMonomial (finiteLowFieldColor j) u) =
      finiteLowFieldValues x e j := by
    apply finiteScaleMonomial_lift V A B ha0 hb0
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact G.zero 0
    · exact G.zero 0
    · exact G.zero 2
    · exact G.zero 1
    exact G.zero 3
  choose y hy using liftY
  choose u hu using liftU
  let L₀ := secondFiniteResidueConstants q ∘ vars 31
  have hym : ρ ∘ y = secondLabelMask false false L₀ :=
    secondFinite_actual_masked_labels q A B ha0 hb0 haParam.le hbl.le false false
      (by exact haParam) (by exact hbl) y hy
  let z := secondChartLift false false L₀ (ρ ∘ u) 0 0
  let m := secondChartMask false false z
  have hL : biScalarLabels m = ρ ∘ y :=
    (secondChartLift_mask_labels false false L₀ (ρ ∘ u) 0 0).trans hym.symm
  have hU : biScalarFields m = ρ ∘ u :=
    secondChartLift_mask_fields false false L₀ (ρ ∘ u) 0 0
  have hsmall (a : I) (h : V a.val<1) : ρ a = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (V.mem_maximalIdeal_iff.mpr h)
  have hp := pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr ha0)
  have hk := pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hb0)
  have hA' := congrArg TrivSqZeroExt.fst (hu 0)
  have hB' := congrArg TrivSqZeroExt.snd (hu 1)
  have h30 := congrArg TrivSqZeroExt.fst (hy 30)
  have h29 := congrArg TrivSqZeroExt.snd (hy 29)
  change (C (u 0)*X).eval₂ ι A=secondOriginalEvenRow.a at hA'
  change B*(C (u 1)).eval₂ ι A=secondOriginalOddRow.b at hB'
  change (C (y 30)*X).eval₂ ι A=secondOriginalTargetLabels 30 at h30
  change B*(C (y 29)).eval₂ ι A=secondOriginalTargetLabels 29 at h29
  rw [eval₂_mul,eval₂_C,eval₂_X] at hA' h30
  rw [eval₂_C] at hB' h29
  let α := u 0-algebraMap ℚ I (3/8)*y 30
  let β := u 1-algebraMap ℚ I (3/8)*y 29
  have hα : ι α=actualSecondShiftedA/A := by
    unfold α
    rw [map_sub,map_mul,map_algebra_rat]
    apply (eq_div_iff ha0).mpr
    unfold actualSecondShiftedA
    linear_combination hA'-algebraMap ℚ PencilSource (3/8)*h30
  have hβ : ι β=secondFiniteShiftedB/B := by
    unfold β
    rw [map_sub,map_mul,map_algebra_rat]
    apply (eq_div_iff hb0).mpr
    unfold secondFiniteShiftedB
    linear_combination hB'-algebraMap ℚ PencilSource (3/8)*h29
  have ha' : z 0 = ρ α := by
    change m 0 = _
    unfold α m z
    rw [map_sub,map_mul,map_algebra_rat,secondChartLift_mask_assignment,←hym]
    rfl
  have hb' : z 1 = ρ β := by
    change m 1 = _
    unfold β m z
    rw [map_sub,map_mul,map_algebra_rat,secondChartLift_mask_assignment,←hym]
    rfl
  have hf' : ι (u 3)=secondOriginalEvenRow.f/A := by
    have h := congrArg TrivSqZeroExt.fst (hu 3)
    change (C (u 3)*X).eval₂ ι A=secondOriginalEvenRow.f at h
    rw [eval₂_mul,eval₂_C,eval₂_X] at h
    exact (eq_div_iff ha0).mpr h
  have hg' : ι (u 4)=secondOriginalOddRow.g/B := by
    have h := congrArg TrivSqZeroExt.snd (hu 4)
    change B*(C (u 4)).eval₂ ι A=secondOriginalOddRow.g at h
    rw [eval₂_C] at h
    exact (eq_div_iff hb0).mpr ((mul_comm _ _).trans h)
  have hv (t : PencilSource) : (∃ s, ι s=t) ↔ V t≤1 := by
    constructor
    · rintro ⟨s,rfl⟩
      exact s.property
    exact fun h => ⟨⟨t,h⟩,rfl⟩
  have unit (t : I) : ρ t ≠ 0 ↔ V (ι t)=1 :=
    SecondPole.residue_unit V ι (Subring.subtype_injective _) hv t
  have za : z 0 ≠ 0 ↔ V actualSecondShiftedA=V A := by
    rw [ha',unit,hα,map_div₀,div_eq_one_iff_eq hp.ne']
  have zb : z 1 ≠ 0 ↔ V secondFiniteShiftedB=V B := by
    rw [hb',unit,hβ,map_div₀,div_eq_one_iff_eq hk.ne']
  have zf : z 2 ≠ 0 ↔ V secondOriginalEvenRow.f=V A := by
    change ρ (u 3) ≠ 0 ↔ _
    rw [unit,hf',map_div₀,div_eq_one_iff_eq hp.ne']
  have zg : z 3 ≠ 0 ↔ V secondOriginalOddRow.g=V B := by
    change ρ (u 4) ≠ 0 ↔ _
    rw [unit,hg',map_div₀,div_eq_one_iff_eq hk.ne']
  let A' : I := ⟨A,has.le⟩
  have hne : A' ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
  let Y' := NormalB.target (fun j => finiteScaleMonomial j.val (y j))
  let X' := finiteLowRowMonomial u
  have hY' : Y'.map φ=Y := by
    unfold Y' Y secondOriginalDualTarget
    rw [NormalB.target_map]
    congr 1
    exact funext hy
  have hX' : mapRowInput φ X'={x with x:=0,u:=0} := finiteLowRow_actual_map φ x e u hu
  have hcent : Centered Y' 32 := NormalB.target_top _
  let g := finiteScaleGrade (D:=I)
  have hrat (c : ℚ) : g.pure 0 (algebraMap ℚ (DualNumber I[X]) c) := by
    change (0:I[X])=0 ∧ True
    exact ⟨rfl,trivial⟩
  have project (j : Fin 3) (h : V ((![secondFiniteActualH0,secondFiniteActualH1,
        secondFiniteActualH] : Fin 3 → DualNumber PencilSource) j).snd < V A*V B) :
      evalR 41 m ((![biProjectedRow0,biProjectedRow1,biProjectedRow2] : Fin 3 → RP) j)=0 := by
    have hgood : g.pure 3 (finiteHighTriple Y' X' j) :=
      finiteHighTriple_good g hrat hcent (finiteScaleTarget_good y) X'
        (finiteScaleMonomial_good 10 (u 0)) (finiteScaleMonomial_good 9 (u 1))
        (finiteScaleMonomial_good 8 (u 2)) (finiteScaleMonomial_good 6 (u 3))
        (finiteScaleMonomial_good 5 (u 4)) j
    obtain ⟨b,hb',hb''⟩ := finiteScaleJet_mixed_coordinate ι (Subring.subtype_injective _)
      ρ A' hne (hsmall A' has) B hb0 (finiteHighTriple Y' X' j) hgood
    have hx : finiteHighTriple Y {x with x:=0,u:=0} j =
        (![secondFiniteActualH0,secondFiniteActualH1,secondFiniteActualH] : Fin 3 → DualNumber PencilSource) j :=
      secondFinite_physical_high_triple j
    change ι b=(φ (finiteHighTriple Y' X' j)).snd/(A*B) at hb'
    rw [finiteHighTriple_map φ hcent,hY',hX',hx] at hb'
    have hr : ρ b=0 := by
      apply hsmall
      change V (ι b) < 1
      rw [hb',map_div₀,map_mul]
      exact (div_lt_one₀ (mul_pos hp hk)).mpr h
    change ρ b=finiteScalePick 3 (ψ (finiteHighTriple Y' X' j)) at hb''
    have hmap := finiteHighTriple_map (R:=DualNumber I[X]) (S:=DualNumber (DualNumber E)) ψ hcent X' j
    rw [hmap,
      show Y'.map ψ=NormalB.target (fun k=>finiteJetMonomial k.val (ρ (y k))) from finiteScaleTarget_jet ρ y,
      show mapRowInput ψ X'=finiteLowRowJet (ρ∘u) from finiteLowRow_jet ρ u] at hb''
    rw [biActualHighSelected,hL,hU]
    exact hb''.symm.trans hr
  have h0 : evalR 41 z chart22Val469=0 := (chartLost9Input0 z).symm.trans (project 0 h₀)
  have hL₀ : AlgebraicIndependent ℚ L₀ := secondFiniteResidueLabels_independent q
  constructor
  · intro hF hG
    have hc : algebraMap ℚ E (2/3) ≠ 0 :=
      (_root_.map_ne_zero (algebraMap ℚ E)).mpr (by norm_num)
    have hab : z 0*z 1≠0 := by
      intro h
      rw [SecondPole.read_469,h,zero_mul,add_zero] at h0
      exact (mul_ne_zero (mul_ne_zero hc (zf.mpr hF)) (zg.mpr hG)) h0
    exact ⟨za.mp (left_ne_zero_of_mul hab),zb.mp (right_ne_zero_of_mul hab)⟩
  intro hα' hβ' h₁
  have h1 : evalR 41 z chart22Val470=0 := (chartLost9Input1 z).symm.trans (project 1 h₁)
  have hab := mul_ne_zero (za.mpr hα') (zb.mpr hβ')
  have hfg := SecondPole.neither_high hL₀ z rfl rfl h0 h1 hab
  exact ⟨zf.mp (left_ne_zero_of_mul hfg),zg.mp (right_ne_zero_of_mul hfg)⟩

#print axioms secondLostControl
#print axioms second_lost_high_exclusion

end
end MultiplicationBudget.BReflection.Semilinear
