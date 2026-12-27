import SecondPoleLinkShiftForms
import SecondFiniteBiJetRowConsumer
import SecondPoleLinkShiftUnits
import SecondFiniteActualHighProjection
import SecondFiniteActualMixedScalar

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MultiplicationBudget.PencilTwist MultiplicationBudget.Ch3Shift
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 26000
variable {E : Type} [Field E] [CharZero E]
def dispTopEval0 (x : ℕ→E) :=
    (2/3*x 2*x 3)+
    (-16*x 0*x 1*x 13*x 13)+
    (-7/6*x 10*x 11*x 13*x 13)+
    (2/3*x 12*x 13*x 13)+
    (4/3*x 10*x 13*x 14)+
    (4/3*x 11*x 13*x 15)+
    (-2/3*x 14*x 15)+
    (-1*x 13*x 16)+
    (-2*x 0*x 1*x 17)+
    (-3/4*x 1*x 10*x 17)+
    (-3/4*x 0*x 11*x 17)+
    (15/32*x 10*x 11*x 17)+
    (-2/3*x 12*x 17)+
    (1*x 1*x 18)+
    (-5/8*x 11*x 18)+
    (1*x 0*x 19)+
    (-5/8*x 10*x 19)+
    (90*x 0*x 1*x 13*x 24)+
    (7/4*x 1*x 10*x 13*x 24)+
    (7/4*x 0*x 11*x 13*x 24)+
    (21/32*x 10*x 11*x 13*x 24)+
    (-2*x 0*x 14*x 24)+
    (-3/4*x 10*x 14*x 24)+
    (-2*x 1*x 15*x 24)+
    (-3/4*x 11*x 15*x 24)+
    (1*x 16*x 24)+
    (-120*x 0*x 1*x 24*x 24)+
    (-1*x 12*x 24*x 24)+
    (1*x 39)

theorem disp_top_eval0 (x : ℕ→E) : evalR 41 x biProjectedRow0=dispTopEval0 x := by
  rw [shift_collect_sound,show shiftCollect biProjectedRow0=
    [(2/3,[2,3]),
     (-16,[0,1,13,13]),
     (-7/6,[10,11,13,13]),
     (2/3,[12,13,13]),
     (4/3,[10,13,14]),
     (4/3,[11,13,15]),
     (-2/3,[14,15]),
     (-1,[13,16]),
     (-2,[0,1,17]),
     (-3/4,[1,10,17]),
     (-3/4,[0,11,17]),
     (15/32,[10,11,17]),
     (-2/3,[12,17]),
     (1,[1,18]),
     (-5/8,[11,18]),
     (1,[0,19]),
     (-5/8,[10,19]),
     (90,[0,1,13,24]),
     (7/4,[1,10,13,24]),
     (7/4,[0,11,13,24]),
     (21/32,[10,11,13,24]),
     (-2,[0,14,24]),
     (-3/4,[10,14,24]),
     (-2,[1,15,24]),
     (-3/4,[11,15,24]),
     (1,[16,24]),
     (-120,[0,1,24,24]),
     (-1,[12,24,24]),
     (1,[39])] by decide +kernel]
  norm_num [shiftFactorsValue,dispTopEval0,map_div₀]
  ring

#print axioms dispTopEval0
#print axioms disp_top_eval0

def dispTopEval1 (x : ℕ→E) :=
    (45*x 0*x 1*x 13)+
    (7/8*x 1*x 10*x 13)+
    (7/8*x 0*x 11*x 13)+
    (21/64*x 10*x 11*x 13)+
    (-1*x 0*x 14)+
    (-3/8*x 10*x 14)+
    (-1*x 1*x 15)+
    (-3/8*x 11*x 15)+
    (1/2*x 16)+
    (-120*x 0*x 1*x 24)+
    (-1*x 12*x 24)

theorem disp_top_eval1 (x : ℕ→E) : evalR 41 x biProjectedRow1=dispTopEval1 x := by
  rw [shift_collect_sound,show shiftCollect biProjectedRow1=
    [(45,[0,1,13]),
     (7/8,[1,10,13]),
     (7/8,[0,11,13]),
     (21/64,[10,11,13]),
     (-1,[0,14]),
     (-3/8,[10,14]),
     (-1,[1,15]),
     (-3/8,[11,15]),
     (1/2,[16]),
     (-120,[0,1,24]),
     (-1,[12,24])] by decide +kernel]
  norm_num [shiftFactorsValue,dispTopEval1,map_div₀]
  ring

#print axioms dispTopEval1
#print axioms disp_top_eval1

def dispTopEval2 (x : ℕ→E) :=
    (120*x 0*x 1)+
    (1*x 12)

theorem disp_top_eval2 (x : ℕ→E) : evalR 41 x biProjectedRow2=dispTopEval2 x := by
  rw [shift_collect_sound,show shiftCollect biProjectedRow2=
    [(120,[0,1]),
     (1,[12])] by decide +kernel]
  norm_num [shiftFactorsValue,dispTopEval2,map_div₀]
  ring

#print axioms dispTopEval2
#print axioms disp_top_eval2

structure DispTop (x : ℕ→E) (z : Fin 31→E) (a l : E) : Prop where
  a0 : x 0=a
  b0 : x 1= -1
  f0 : x 2=0
  g0 : x 3=0
  y30 : x 10=l*z 30
  y29 : x 11=24
  n : x 12=l*z 27
  y28 : x 13=z 28
  y25 : x 14=z 25
  y26 : x 15=l*z 26
  y23 : x 16=l*z 23
  y24 : x 17=z 24
  y22 : x 18=l*z 22
  y21 : x 19=z 21
  d : x 24=z 17
  y19 : x 39=l*z 19

theorem disp_top_form (x : ℕ→E) (z : Fin 31→E) (a l : E) (h : DispTop x z a l) :
    evalR 41 x biProjectedRow0=dispA0 z*a+dispB0 z*l ∧
    evalR 41 x biProjectedRow1=dispA1 z*a+dispB1 z*l ∧
    evalR 41 x biProjectedRow2= -120*a+z 27*l := by
  rw [disp_top_eval0,disp_top_eval1,disp_top_eval2,dispTopEval0,dispTopEval1,dispTopEval2,
    h.a0,h.b0,h.f0,h.g0,h.y30,h.y29,h.n,h.y28,h.y25,h.y26,h.y23,h.y24,h.y22,h.y21,h.d,h.y19,
    dispA0,dispB0,dispA1,dispB1]
  exact ⟨by ring,by ring,by ring⟩

#print axioms DispTop
#print axioms disp_top_form
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000
variable {D K Γ : Type} [CommRing D] [Field K] [LinearOrderedCommGroupWithZero Γ]

def dispCoord (A B : K) (j : ℕ) (z : DualNumber K) : K :=
  match j%4 with
  | 0 => z.fst
  | 1 => z.snd/B
  | 2 => z.fst/A
  | _ => z.snd/A/B

theorem disp_lift (v : Valuation K Γ) (i : D →+* K)
    (hv : ∀ x, (∃ a, i a=x) ↔ v x≤1)
    (A B : K) (ha : A≠0) (hb : B≠0) (j : ℕ) (z : DualNumber K)
    (hz : finiteValColor v (v A) (v B) j z) :
    ∃ y : D, i y=dispCoord A B j z ∧
      finiteDualScaleMap (eval₂RingHom i A) B (finiteScaleMonomial j y)=z := by
  have hp := pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr ha)
  have hq := pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr hb)
  have hh : j%4=0 ∨ j%4=1 ∨ j%4=2 ∨ j%4=3 := by omega
  rcases hh with h|h|h|h <;> simp only [finiteValColor,dispCoord,h] at hz ⊢
  · obtain ⟨a,he⟩ := (hv _).mpr hz.2
    refine ⟨a,he,?_⟩
    simp only [finiteScaleMonomial,h]
    apply TrivSqZeroExt.ext
    · change (C a).eval₂ i A=z.fst
      rwa [eval₂_C]
    change B*(0:D[X]).eval₂ i A=z.snd
    rw [eval₂_zero,mul_zero,hz.1]
  · have h' : v (z.snd/B)≤1 := by
      rw [map_div₀];exact (div_le_one₀ hq).mpr hz.2
    obtain ⟨a,he⟩ := (hv _).mpr h'
    refine ⟨a,he,?_⟩
    simp only [finiteScaleMonomial,h]
    apply TrivSqZeroExt.ext
    · change (0:D[X]).eval₂ i A=z.fst
      rw [eval₂_zero,hz.1]
    change B*(C a).eval₂ i A=z.snd
    rw [eval₂_C,he,mul_div_cancel₀ _ hb]
  · have h' : v (z.fst/A)≤1 := by
      rw [map_div₀];exact (div_le_one₀ hp).mpr hz.2
    obtain ⟨a,he⟩ := (hv _).mpr h'
    refine ⟨a,he,?_⟩
    simp only [finiteScaleMonomial,h]
    apply TrivSqZeroExt.ext
    · change (C a*X).eval₂ i A=z.fst
      rw [eval₂_mul,eval₂_C,eval₂_X,he,div_mul_cancel₀ _ ha]
    change B*(0:D[X]).eval₂ i A=z.snd
    rw [eval₂_zero,mul_zero,hz.1]
  have h' : v (z.snd/A/B)≤1 := by
    rw [div_div,map_div₀,map_mul]
    exact (div_le_one₀ (mul_pos hp hq)).mpr hz.2
  obtain ⟨a,he⟩ := (hv _).mpr h'
  refine ⟨a,he,?_⟩
  simp only [finiteScaleMonomial,h]
  apply TrivSqZeroExt.ext
  · change (0:D[X]).eval₂ i A=z.fst
    rw [eval₂_zero,hz.1]
  change B*(C a*X).eval₂ i A=z.snd
  rw [eval₂_mul,eval₂_C,eval₂_X,he,←mul_assoc,mul_div_cancel₀ _ hb,div_mul_cancel₀ _ ha]

#print axioms dispCoord
#print axioms disp_lift
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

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

open MF25.ReflectionSixthPacket.RatJet

def secondShiftInput : RowInput (DualNumber PencilSource) :=
  {secondOriginalDualRow with t:=0,c:=0,s:=0,r:=0}

def secondShiftChart (q : SecondActualPrime) (A B : PencilSource) : ℕ→secondK q :=
  let r := takeResidue (primeToField (secondIdeal q))
  let y : Fin 31→secondK q := fun j =>
    r (dispCoord A B j.val (secondDualTargetLabels secondOriginalTargetLabels j))
  let u : Fin 10→secondK q := fun j =>
    r (dispCoord A B (finiteLowFieldColor j) (finiteLowFieldValues secondShiftInput 0 j))
  biChartAssignment y u 0 0

def secondShiftHigh : Fin 3→PencilSource :=
  fun j => ((![secondFiniteActualH0,secondFiniteActualH1,secondFiniteActualH] :
    Fin 3→DualNumber PencilSource) j).snd

/-- Avoid specializing the polynomial calculation to a particular
localization. Only the two scalar maps and their mixed fiber are needed. -/
theorem second_shift_jet_actual {I E : Type} [CommRing I] [IsDomain I] [Algebra ℚ I]
    [Field E] [Algebra ℚ E] (ι : I→+*PencilSource) (hi : Function.Injective ι) (ρ : I→+*E)
    (A B : PencilSource) (A' : I) (hne : A'≠0) (hA' : ι A'=A) (hsmall : ρ A'=0)
    (hb0 : B≠0) (y : Fin 31→I) (u : Fin 10→I)
    (hy : ∀ k : Fin 31,finiteDualScaleMap (eval₂RingHom ι A) B (finiteScaleMonomial k.val (y k))=
      secondDualTargetLabels secondOriginalTargetLabels k)
    (hu : ∀ k : Fin 10,finiteDualScaleMap (eval₂RingHom ι A) B (finiteScaleMonomial (finiteLowFieldColor k) (u k))=
      finiteLowFieldValues secondShiftInput 0 k) (j : Fin 3) :
    ∃ b : I,ι b=secondShiftHigh j/(A*B) ∧
      ρ b=evalR 41 (biChartAssignment (ρ ∘ y) (ρ ∘ u) 0 0)
        ((![biProjectedRow0,biProjectedRow1,biProjectedRow2] : Fin 3→RP) j) := by
  let φ := finiteDualScaleMap (eval₂RingHom ι A) B
  let ψ := finiteDualScaleMap (finiteScaleJet ρ) 1
  let x := secondShiftInput
  let Y := secondOriginalDualTarget
  let e : DualNumber PencilSource := 0
  let Y' := NormalB.target (fun j => finiteScaleMonomial j.val (y j))
  let X' := finiteLowRowMonomial u
  have hY' : Y'.map φ=Y := by
    unfold Y' Y secondOriginalDualTarget
    rw [NormalB.target_map]
    exact congrArg NormalB.target (funext hy)
  have hX' : mapRowInput φ X'={x with x:=0,u:=0} := finiteLowRow_actual_map φ x e u hu
  have hcent : Centered Y' 32 := NormalB.target_top _
  let g := finiteScaleGrade (D:=I)
  have hrat (c : ℚ) : g.pure 0 (algebraMap ℚ (DualNumber I[X]) c) := by
    change (0:I[X])=0 ∧ True
    exact ⟨rfl,trivial⟩
  have hgood : g.pure 3 (finiteHighTriple Y' X' j) :=
    finiteHighTriple_good g hrat hcent (finiteScaleTarget_good y) X'
      (finiteScaleMonomial_good 10 (u 0)) (finiteScaleMonomial_good 9 (u 1))
      (finiteScaleMonomial_good 8 (u 2)) (finiteScaleMonomial_good 6 (u 3))
      (finiteScaleMonomial_good 5 (u 4)) j
  obtain ⟨b,hb',hb''⟩ := finiteScaleJet_mixed_coordinate ι hi
    ρ A' hne hsmall B hb0 (finiteHighTriple Y' X' j) hgood
  have hx : finiteHighTriple Y {x with x:=0,u:=0} j =
      (![secondFiniteActualH0,secondFiniteActualH1,secondFiniteActualH] : Fin 3 → DualNumber PencilSource) j :=
    secondFinite_physical_high_triple j
  rw [hA'] at hb'
  change ι b=(φ (finiteHighTriple Y' X' j)).snd/(A*B) at hb'
  rw [finiteHighTriple_map φ hcent,hY',hX',hx] at hb'
  change ι b=secondShiftHigh j/(A*B) at hb'
  change ρ b=finiteScalePick 3 (ψ (finiteHighTriple Y' X' j)) at hb''
  have hmap := finiteHighTriple_map (R:=DualNumber I[X]) (S:=DualNumber (DualNumber E)) ψ hcent X' j
  rw [hmap,
    show Y'.map ψ=NormalB.target (fun k=>finiteJetMonomial k.val (ρ (y k))) from finiteScaleTarget_jet ρ y,
    show mapRowInput ψ X'=finiteLowRowJet (ρ∘u) from finiteLowRow_jet ρ u] at hb''
  refine ⟨b,hb',?_⟩
  rw [biActualHighSelected,biChartAssignment_labels,biChartAssignment_fields]
  exact hb''

#print axioms second_shift_jet_actual

/-- The upper triple is computed in the original residue field, even
if one of the omitted source coordinates has a pole. -/
theorem second_shift_high_project (q : SecondActualPrime) (A B : PencilSource)
    (ha0 : A≠0) (hb0 : B≠0)
    (has : secondV q A<1) (haParam : secondV q trueParam≤secondV q A)
    (hbl : 1≤secondV q B)
    (ha : secondV q secondOriginalEvenRow.a≤secondV q A)
    (hb : secondV q secondOriginalOddRow.b≤secondV q B)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤secondV q A)
    (hg : secondV q secondOriginalOddRow.g≤secondV q B) (j : Fin 3) :
    let r := takeResidue (primeToField (secondIdeal q))
    let m := secondShiftChart q A B
    secondV q (secondShiftHigh j/(A*B))≤1 ∧
    r (secondShiftHigh j/(A*B))=evalR 41 m
      ((![biProjectedRow0,biProjectedRow1,biProjectedRow2] : Fin 3→RP) j) := by
  let V := secondV q
  let I := secondDVR q
  let E := secondK q
  let _ : Algebra ℚ I := ((ground (F:=L 31) (secondIdeal q)).comp (algebraMap ℚ (L 31))).toAlgebra
  let ι := primeToField (secondIdeal q)
  let ρ := IsLocalRing.residue I
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ a, ι a=x) ↔ V x≤1 := second_scalar_local_iff q
  let φ := finiteDualScaleMap (eval₂RingHom ι A) B
  let x := secondShiftInput
  let Y := secondOriginalDualTarget
  let e : DualNumber PencilSource := 0
  have hY := secondFinite_target_grade q A B has.le haParam hbl
  let G := secondFiniteValGrade V (V A) (V B) has.le
  obtain ⟨hα₀,hβ₀,hδ₀,hf₀,hg₀,_⟩ := second_original_colors
  have h0 : G.pure 10 x.a := ⟨hα₀,ha⟩
  have h1 : G.pure 9 x.b := ⟨hβ₀,hb⟩
  have h2 : G.pure 8 x.d := ⟨hδ₀,hd⟩
  have h3 : G.pure 6 x.f := ⟨hf₀,hf⟩
  have h4 : G.pure 5 x.g := ⟨hg₀,hg⟩
  have liftY (k : Fin 31) : ∃ y : I,
      ι y=dispCoord A B k.val (secondDualTargetLabels secondOriginalTargetLabels k) ∧
      φ (finiteScaleMonomial k.val y)=secondDualTargetLabels secondOriginalTargetLabels k := by
    have hj := hY k.val
    change finiteValColor V (V A) (V B) k.val (Y.coeff k.val) at hj
    have h : Y.coeff k.val=secondDualTargetLabels secondOriginalTargetLabels k := by
      simp only [Y,secondOriginalDualTarget,NormalB.target,coeff_add,coeff_X_pow,NormalB.series_get,
        show ¬k.val=32 by omega,ite_false,zero_add]
    rw [h] at hj
    exact disp_lift V ι hv A B ha0 hb0 k.val _ hj
  have liftU (k : Fin 10) : ∃ u : I,
      ι u=dispCoord A B (finiteLowFieldColor k) (finiteLowFieldValues x e k) ∧
      φ (finiteScaleMonomial (finiteLowFieldColor k) u)=finiteLowFieldValues x e k := by
    apply disp_lift V ι hv A B ha0 hb0
    fin_cases k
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
  choose y hy' hy using liftY
  choose u hu' hu using liftU
  let m := secondShiftChart q A B
  have hm : m=biChartAssignment (ρ ∘ y) (ρ ∘ u) 0 0 := by
    have h₁ (k : Fin 31) : takeResidue ι (dispCoord A B k.val
        (secondDualTargetLabels secondOriginalTargetLabels k))=ρ (y k) := by
      rw [←hy' k,take_from ι hi]
    have h₂ (k : Fin 10) : takeResidue ι (dispCoord A B (finiteLowFieldColor k)
        (finiteLowFieldValues x e k))=ρ (u k) := by
      rw [←hu' k,take_from ι hi]
    exact congrArg₂ (fun a b => biChartAssignment a b 0 0) (funext h₁) (funext h₂)
  obtain ⟨A',hA'⟩ := (hv A).mpr has.le
  have hne : A'≠0 := fun h => ha0 (by rw [←hA',h,map_zero])
  have hsmall : ρ A'=0 := strict_zero V ι hi hv _ (by rwa [hA'])
  obtain ⟨b,hb',hb''⟩ := second_shift_jet_actual ι hi ρ A B A' hne hA' hsmall hb0 y u hy hu j
  refine ⟨(hv _).mp ⟨b,hb'⟩,?_⟩
  change takeResidue ι (secondShiftHigh j/(A*B))=evalR 41 m _
  rw [←hb',take_from ι hi,hm]
  exact hb''

#print axioms secondShiftInput
#print axioms secondShiftChart
#print axioms secondShiftHigh
#print axioms second_shift_high_project

end
end MultiplicationBudget.BReflection.Semilinear
