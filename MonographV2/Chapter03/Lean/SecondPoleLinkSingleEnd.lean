import SecondPoleLinkSingleSlope
import SecondPoleLinkSingleLead
import SecondPoleLinkSingleRank
import SecondPoleLinkDeepLost

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 70000
set_option maxRecDepth 3500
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
local instance : Algebra ℚ (DualNumber PencilSource) := secondDualRatAlgebra PencilSource



theorem secondGenerated_div_near (q : SecondActualPrime) (K : IntermediateField ℚ (secondK q))
    (A x y : PencilSource) (hy : y/A∈secondGenerated q K)
    (h : secondV q (x-y)<secondV q A) : x/A∈secondGenerated q K := by
  refine secondGenerated_near q K _ _ hy ?_
  rw [←sub_div,map_div₀]
  exact (div_lt_one₀ (zero_le.trans_lt h)).mpr h

theorem second_cuts_transfer {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation E Γ) (S : Subring E)
    (near : ∀ A x y : E, y/A∈S → v (x-y)<v A → x/A∈S)
    (A B : E) (small : v A≤1) (D P : (DualNumber E)[X]) (a b r U V : E)
    (hU : v U=v A) (hV : v V=v B) (h0 : U≠0) (hm : U∈S) :
    let g := weightedGrade S U V h0 hm
    let g₀ := secondFiniteValGrade v (v A) (v B) small
    g₀.Good D → g₀.Good P →
    v ((cut D P 6).fst-r*(-8*a))<v A →
    v ((cut D P 5).snd-r*(-8*b))<v B →
    a/U∈S → b/V∈S → r∈S → g.pure 2 (cut D P 6) ∧ g.pure 1 (cut D P 5) := by
  let g := secondFiniteValGrade v (v A) (v B) small
  dsimp only
  intro hD hP h6 h5 ha hb hr
  have hD6 : (cut D P 6).snd=0 := (cut_good g hD hP 6).1
  have hD5 : (cut D P 5).fst=0 := (cut_good g hD hP 5).1
  have h8 := S.neg_mem (show (8:E)∈S from natCast_mem S 8)
  refine ⟨⟨?_,?_⟩,hD5,?_⟩
  · change (cut D P 6).snd/V=0
    rw [hD6,zero_div]
  · change (cut D P 6).fst/U∈S
    refine near U _ (r*(-8*a)) ?_ (h6.trans_eq hU.symm)
    rw [mul_div_assoc,mul_div_assoc]
    exact S.mul_mem hr (S.mul_mem h8 ha)
  change (cut D P 5).snd/V∈S
  refine near V _ (r*(-8*b)) ?_ (h5.trans_eq hV.symm)
  rw [mul_div_assoc,mul_div_assoc]
  exact S.mul_mem hr (S.mul_mem h8 hb)

#print axioms second_cuts_transfer

theorem second_deep_single_cuts (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondTopFrame q A B) (hd : secondV q secondOriginalEvenRow.d≤1)
    (r : PencilSource)
    (h6 : secondV q ((deepCut 6).fst-r*(-8*actualSecondShiftedA))<secondV q A)
    (h5 : secondV q ((deepCut 5).snd-r*(-8*secondFiniteShiftedB))<secondV q B)
    (K : IntermediateField ℚ (secondK q)) (U V : PencilSource)
    (hU : secondV q U=secondV q A) (hV : secondV q V=secondV q B)
    (h0 : U≠0) (hm : U∈secondGenerated q K) :
    let S := secondGenerated q K
    let g := weightedGrade S U V h0 hm
    actualSecondShiftedA/U∈S → secondFiniteShiftedB/V∈S → r∈S →
    g.pure 2 (deepCut 6) ∧ g.pure 1 (deepCut 5) := by
  let v := secondV q
  have hA0 := (_root_.map_ne_zero v).mp F.pos.ne'
  have hp := zero_lt_one.trans_le F.big
  have hB0 := (_root_.map_ne_zero v).mp hp.ne'
  have he := second_undisplaced_grade q A B hA0 hB0 F.small.le F.param
    F.big F.a F.b hd F.f F.g
  let Y := secondOriginalDualTarget
  let T := sectionT Y secondOriginalDualRow
  exact second_cuts_transfer v (secondGenerated q K) (secondGenerated_div_near q K)
    A B F.small.le (vOf Y T) (pOf Y T) actualSecondShiftedA
    secondFiniteShiftedB r U V hU hV h0 hm he.2.2.1 he.2.2.2.1 h6 h5

#print axioms secondGenerated_div_near
#print axioms second_deep_single_cuts





theorem second_lead_slot (q : SecondActualPrime)
    (K : IntermediateField ℚ (secondK q)) (a y A : PencilSource)
    (hy : secondV q y<secondV q A)
    (ha : secondV q (a-algebraMap ℚ PencilSource (3/8)*y)=secondV q A)
    (hy' : y/A∈secondGenerated q K)
    (ha' : (a-algebraMap ℚ PencilSource (3/8)*y)/A∈secondGenerated q K) :
    (y-a)/A≠0 ∧ ((y-a)/A)⁻¹∈secondGenerated q K := by
  let v := secondV q
  let S := secondGenerated q K
  let c := algebraMap ℚ PencilSource (3/8)
  have hrat : v c≤1 := by
    unfold c
    rw [←map_algebra_rat (baseEmbedding familyTwo familyTwo_injective) (3/8)]
    exact secondAdic_base_le_one q _
  have h₁ : v (c*y)<v A := by
    rw [map_mul];exact (mul_le_of_le_one_left zero_le hrat).trans_lt hy
  have h₂ := v.map_add_eq_of_lt_left (h₁.trans_eq ha.symm)
  rw [sub_add_cancel,ha] at h₂
  have h₃ : v (-a)=v A := by rw [v.map_neg,h₂]
  have hu : v ((y-a)/A)=1 := by
    rw [map_div₀,sub_eq_add_neg,add_comm,v.map_add_eq_of_lt_left (hy.trans_eq h₃.symm),
      h₃,div_self (zero_le.trans_lt hy).ne']
  refine ⟨(_root_.map_ne_zero v).mp (hu.trans_ne one_ne_zero),secondGenerated_inv q K _ ?_ hu⟩
  have h : a/A∈S := by
    rw [show a/A=(a-c*y)/A+c*(y/A) by ring]
    exact S.add_mem ha' (S.mul_mem (secondGenerated_rat q K (3/8)) hy')
  rw [sub_div]
  exact S.sub_mem hy' h

theorem second_lead_cancel (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondTopFrame q A B)
    (K : IntermediateField ℚ (secondK q)) (U V : PencilSource)
    (hU : secondV q U=secondV q A) (hV : secondV q V=secondV q B)
    (h0 : U≠0) (hm : U∈secondGenerated q K)
    (ha : actualSecondShiftedA/U∈secondGenerated q K)
    (hb : secondFiniteShiftedB/V∈secondGenerated q K)
    (h30 : secondOriginalTargetLabels 30/U∈secondGenerated q K)
    (h29 : secondOriginalTargetLabels 29/V∈secondGenerated q K) :
    let Y := secondOriginalDualTarget
    let w := secondOriginalDualRow
    let T := sectionT Y w
    let g := weightedGrade (secondGenerated q K) U V h0 hm
    let g₀ := secondFiniteValGrade (secondV q) (secondV q A) (secondV q B) F.small.le
    ((secondV q trueParam<secondV q A ∧ secondV q actualSecondShiftedA=secondV q A ∧
        g.pure 2 (Y.coeff 22) ∧ g.pure 2 (Y.coeff 18)) ∨
      (1<secondV q B ∧ secondV q secondFiniteShiftedB=secondV q B ∧
        g.pure 1 (Y.coeff 21) ∧ g.pure 1 (Y.coeff 17))) → LeadingCancel g g₀ Y T := by
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let T := sectionT Y w
  let W := vOf Y T
  let S := secondGenerated q K
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have hT : SectionOK Y w T := sectionT_ok hy _
  obtain ⟨v6,v5,_⟩ := actual_second_H_constant hy w
  change W.coeff 6=Y.coeff 30-2*w.a at v6
  change W.coeff 5=Y.coeff 29-2*w.b at v5
  dsimp only
  rintro (⟨hz,hα,h22,h18⟩|⟨hz,hβ,h21,h17⟩)
  · let c := W.coeff 6+T.coeff 10
    have h30' : Y.coeff 30=(⟨secondOriginalTargetLabels 30,0⟩:DualNumber PencilSource) :=
      second_dual_ground 30
    have h : c.fst=secondOriginalTargetLabels 30-secondOriginalEvenRow.a := by
      unfold c
      rw [v6,hT.a,h30']
      change secondOriginalTargetLabels 30-2*secondOriginalEvenRow.a+secondOriginalEvenRow.a=_
      ring
    have ht : secondV q (secondOriginalTargetLabels 30)<secondV q U := by
      rw [secondAdic_target_exact,show dst₂ (30:Fin 31)%2=1 by decide,pow_one,hU]
      exact hz
    have hp : c.fst/U≠0 ∧ (c.fst/U)⁻¹∈S := by
      rw [h]
      exact second_lead_slot q K secondOriginalEvenRow.a (secondOriginalTargetLabels 30) U ht (hα.trans hU.symm) h30 ha
    obtain ⟨hx,hy'⟩ := cancel_even S U V h0 hm c hp.1 hp.2
    exact Or.inl ⟨h22,h18,fun x h' => hx x h'.1,fun x h' => hy' x h'.1⟩
  let c := W.coeff 5+T.coeff 9
  have h29' : Y.coeff 29=(⟨0,secondOriginalTargetLabels 29⟩:DualNumber PencilSource) :=
    second_dual_ground 29
  have h : c.snd=secondOriginalTargetLabels 29-secondOriginalOddRow.b := by
    unfold c
    rw [v5,hT.b,h29']
    change secondOriginalTargetLabels 29-(2*secondOriginalOddRow.b+0*w.b.fst)+secondOriginalOddRow.b=_
    ring
  have ht : secondV q (secondOriginalTargetLabels 29)<secondV q V := by
    rw [secondAdic_target_exact,show dst₂ (29:Fin 31)%2=0 by decide,pow_zero,hV]
    exact hz
  have hp : c.snd/V≠0 ∧ (c.snd/V)⁻¹∈S := by
    rw [h]
    exact second_lead_slot q K secondOriginalOddRow.b (secondOriginalTargetLabels 29) V ht (hβ.trans hV.symm) h29 hb
  obtain ⟨hx,hy'⟩ := cancel_odd S U V h0 hm c hp.1 hp.2
  exact Or.inr ⟨h21,h17,fun x h' => hx x h'.1,fun x h' => hy' x h'.1⟩

#print axioms second_lead_slot
#print axioms second_lead_cancel


theorem second_single_mid (q : SecondActualPrime) (hq : secondGood q)
    (A B : PencilSource) (F : SecondTopFrame q A B)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hj : secondV q secondFiniteActualH1.snd<secondV q A*secondV q B)
    (K : IntermediateField ℚ (secondK q))
    (hd' : secondOriginalEvenRow.d∈secondGenerated q K)
    (hm : secondTrueY 28∈secondGenerated q K) :
    let v := secondV q
    let S := secondGenerated q K
    let y := secondTrueY
    let a := actualSecondShiftedA
    let b := secondFiniteShiftedB
    (v trueParam<v A → v B=1 → v a=v A → b∈S → y 29∈S → y 25∈S) ∧
    (v A=v trueParam → 1<v B → v b=v B → a/trueParam∈S → y 30∈S → y 26∈S) := by
  let v := secondV q
  let S := secondGenerated q K
  let z := trueParam
  let a := actualSecondShiftedA
  let b := secondFiniteShiftedB
  let y := secondTrueY
  let d := secondOriginalEvenRow.d
  let X := 45*y 28-120*d
  have hX : X∈S := S.sub_mem (S.mul_mem (show (45:PencilSource)∈S from natCast_mem S 45) hm) (S.mul_mem (show (120:PencilSource)∈S from natCast_mem S 120) hd')
  have h8 : (1/8:PencilSource)∈S := by
    have h := secondGenerated_rat q K (1/8)
    rwa [map_div₀,map_one,map_ofNat] at h
  have adjust (w : PencilSource) (hw : w∈S) : 7*w*y 28/8∈S := by
    rw [show 7*w*y 28/8=7*w*y 28*(1/8) by ring]
    exact S.mul_mem (S.mul_mem (S.mul_mem (show (7:PencilSource)∈S from natCast_mem S 7) hw) hm) h8
  have near : v z<v A*v B → v (a*Q y true+b*z*Q y false-a*b*X)<v A*v B :=
    fun h => second_single_slope q hq A B (F.a.trans F.small.le) hd F.small F.big F.alpha
      F.beta F.param h hj
  constructor
  · intro hA hB ha hb hw
    have hz : v z<v A*v B := by rw [hB,mul_one];exact hA
    have hk : v (b*z*Q y false)<v A*v B := by
      rw [map_mul,(second_intermediate_units q).2.1,mul_one,map_mul,hB,mul_one]
      exact (mul_le_of_le_one_left zero_le (F.beta.trans hB.le)).trans_lt hA
    have h := v.map_sub_lt (near hz) hk
    rw [show a*Q y true+b*z*Q y false-a*b*X-b*z*Q y false=a*(Q y true-b*X) by ring,
      map_mul,ha,hB,mul_one] at h
    have h' : v (Q y true-b*X)<1 :=
      (mul_lt_mul_iff_right₀ F.pos).mp (h.trans_eq (mul_one _).symm)
    have hq' := secondGenerated_near q K _ _ (S.mul_mem hb hX) h'
    change y 25-7*y 29*y 28/8∈S at hq'
    have h'' := S.add_mem hq' (adjust _ hw)
    rwa [sub_add_cancel] at h''
  intro hA hB hb ha hw
  have hp := F.pos.trans_eq hA
  have hz0 := (_root_.map_ne_zero v).mp hp.ne'
  have hz : v z<v A*v B := hA.symm.trans_lt (lt_mul_of_one_lt_right F.pos hB)
  have hk : v (a*Q y true)<v A*v B := by
    rw [map_mul,(second_intermediate_units q).2.2,mul_one]
    exact F.alpha.trans_lt (lt_mul_of_one_lt_right F.pos hB)
  have h := v.map_sub_lt (near hz) hk
  have hs : a*Q y true+b*z*Q y false-a*b*X-a*Q y true=z*b*(Q y false-a/z*X) := by
    change z≠0 at hz0
    field_simp
    ring
  rw [hs,map_mul,map_mul,hb] at h
  have h' : v (Q y false-a/z*X)<1 := by
    change v A=v z at hA
    rw [←hA] at h
    exact (mul_lt_mul_iff_right₀ (mul_pos F.pos (zero_lt_one.trans hB))).mp
      (h.trans_eq (mul_one _).symm)
  have hq' := secondGenerated_near q K _ _ (S.mul_mem ha hX) h'
  change y 26-7*y 30*y 28/8∈S at hq'
  have h'' := S.add_mem hq' (adjust _ hw)
  rwa [sub_add_cancel] at h''

#print axioms second_single_mid




theorem second_single_project (q : SecondActualPrime)
    (A B : PencilSource) (F : SecondTopFrame q A B)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (flat : SecondFlatRows q A B)
    (r : PencilSource)
    (h6 : secondV q ((deepCut 6).fst-r*(-8*actualSecondShiftedA))<secondV q A)
    (h5 : secondV q ((deepCut 5).snd-r*(-8*secondFiniteShiftedB))<secondV q B)
    (K : IntermediateField ℚ (secondK q)) (U V : PencilSource)
    (hU : secondV q U=secondV q A) (hV : secondV q V=secondV q B)
    (hz : secondV q trueParam<secondV q A*secondV q B) :
    let S := secondGenerated q K
    let y := secondTrueY
    let v := secondV q
    let a := actualSecondShiftedA
    let b := secondFiniteShiftedB
    a/U∈S → b/V∈S → r∈S → secondOriginalEvenRow.d∈S → y 24∈S → y 28∈S →
    y 30*trueParam/U∈S → y 29/V∈S → y 26*trueParam/U∈S → y 25/V∈S →
    ((v trueParam<v A ∧ v a=v A ∧ y 22*trueParam/U∈S ∧ y 18*trueParam/U∈S) ∨
      (1<v B ∧ v b=v B ∧ y 21/V∈S ∧ y 17/V∈S)) →
    y 22*trueParam/U∈S ∧ y 21/V∈S ∧ y 20∈S ∧ y 18*trueParam/U∈S ∧ y 17/V∈S := by
  let S := secondGenerated q K
  let y := secondTrueY
  let v := secondV q
  let Y := secondOriginalDualTarget
  have pu : 0<v U := F.pos.trans_eq hU.symm
  have pv : 0<v V := (zero_lt_one.trans_le F.big).trans_eq hV.symm
  have h0 : U≠0 := (_root_.map_ne_zero v).mp pu.ne'
  have hm : U∈S := secondGenerated_small q K _ (hU.trans_lt F.small)
  let g := weightedGrade S U V h0 hm
  have hY : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  dsimp only
  intro ha hb hr hd' h24 h28 h30 h29 h26 h25 side
  have h30' : secondOriginalTargetLabels 30/U∈S := by
    rw [secondOriginalTargetLabels,scale,show dst₂ (30:Fin 31)%2=1 by decide,pow_one]
    exact h30
  have h29' : secondOriginalTargetLabels 29/V∈S := by
    rw [secondOriginalTargetLabels,scale,show dst₂ (29:Fin 31)%2=0 by decide,pow_zero,mul_one]
    exact h29
  have hy₀ (j : Fin 31) : y j*trueParam/V/U∈S := by
    refine secondGenerated_small q K _ ?_
    have hu : v (y j)=1 := secondAdic_trueLabels_unit q j
    rw [map_div₀,map_div₀,map_mul,hu,one_mul,div_lt_one₀ pu,div_lt_iff₀ pv,hU,hV]
    exact hz
  have label := second_weighted_label S U V h0 hm
  have high : Above g Y 24 := by
    intro i hi
    rcases lt_or_ge i 31 with h|h
    · interval_cases i
      · exact (label 24).mpr h24
      · exact (label 25).mpr h25
      · exact (label 26).mpr h26
      · exact (label 27).mpr (hy₀ 27)
      · exact (label 28).mpr h28
      · exact (label 29).mpr h29
      · exact (label 30).mpr h30
    rcases lt_trichotomy i 32 with h'|rfl|h'
    · rw [show i=32-1 by omega,hY.prev (by decide)]
      exact g.zero _
    · rw [hY.top];exact g.period (by decide) g.one
    rw [coeff_eq_zero_of_natDegree_lt (hY.degree.trans_lt h')]
    exact g.zero _
  have ha' : secondOriginalEvenRow.a/U∈S := by
    have ha₀ := S.add_mem ha (S.mul_mem (secondGenerated_rat q K (3/8)) h30')
    rwa [←mul_div_assoc,←add_div,actualSecondShiftedA,sub_add_cancel] at ha₀
  have hb' : secondOriginalOddRow.b/V∈S := by
    have hb₀ := S.add_mem hb (S.mul_mem (secondGenerated_rat q K (3/8)) h29')
    rwa [←mul_div_assoc,←add_div,secondFiniteShiftedB,sub_add_cancel] at hb₀
  have cuts := second_deep_single_cuts q A B F hd r h6 h5 K U V hU hV h0 hm ha hb hr
  have hs := second_lead_cancel q A B F K U V hU hV h0 hm ha hb h30' h29' (by
    rcases side with ⟨h,h',h22,h18⟩|⟨h,h',h21,h17⟩
    · exact Or.inl ⟨h,h',(label 22).mpr h22,(label 18).mpr h18⟩
    exact Or.inr ⟨h,h',(label 21).mpr h21,(label 17).mpr h17⟩)
  have proj := second_single_core q A B F hd flat K U V hU hV h0 hm
    ha' hb' hd' high ((label 19).mpr (hy₀ 19)) cuts.1 cuts.2 hs
  exact ⟨(label 22).mp proj.1,(label 21).mp proj.2.1,(label 20).mp proj.2.2.1,
    (label 18).mp proj.2.2.2.1,(label 17).mp proj.2.2.2.2⟩

#print axioms second_single_project




theorem second_single_impossible (q : SecondActualPrime) (hq : secondGood q)
    (A B : PencilSource) (F : SecondTopFrame q A B)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (flat : SecondFlatRows q A B)
    (r : PencilSource) (hr : secondV q r≤1)
    (h6 : secondV q ((deepCut 6).fst-r*(-8*actualSecondShiftedA))<secondV q A)
    (h5 : secondV q ((deepCut 5).snd-r*(-8*secondFiniteShiftedB))<secondV q B)
    (side :
      (secondV q trueParam<secondV q A ∧ secondV q B=1 ∧ secondV q actualSecondShiftedA=secondV q A) ∨
      (secondV q A=secondV q trueParam ∧ 1<secondV q B ∧ secondV q secondFiniteShiftedB=secondV q B)) :
    False := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let a := actualSecondShiftedA
  let b := secondFiniteShiftedB
  let y := secondTrueY
  have hj := flat.j
  rcases side with ⟨hA,hB,ha⟩|⟨hA,hB,hb⟩
  · have hp := F.pos.trans_eq ha.symm
    have h0 := (_root_.map_ne_zero v).mp hp.ne'
    have hz : v trueParam<v A*v B := by rw [hB,mul_one];exact hA
    refine second_single_rank q false b z.d r (F.beta.trans hB.le) hd hr ?_
    intro K
    let S := secondGenerated q K
    dsimp only
    intro hb hd' hr' h24 h28 h29
    have h25 : y 25∈S := (second_single_mid q hq A B F hd hj K hd' h28).1 hA hB ha hb h29
    have lost (j : Fin 31) : y j*trueParam/a∈S := by
      refine secondGenerated_small q K _ ?_
      have hu : v (y j)=1 := secondAdic_trueLabels_unit q j
      rw [map_div₀,map_mul,hu,one_mul,div_lt_one₀ hp,ha]
      exact hA
    have hh := second_single_project q A B F hd flat r h6 h5 K a 1 ha
      ((map_one v).trans hB.symm) hz
    change a/a∈S → b/1∈S → _ at hh
    rw [div_self h0] at hh
    simp only [div_one] at hh
    have hproj := hh S.one_mem hb hr' hd' h24 h28 (lost 30) h29
      (lost 26) h25 (Or.inl ⟨hA,ha,lost 22,lost 18⟩)
    exact ⟨h25,hproj.2.1,hproj.2.2.1,hproj.2.2.2.2⟩
  have hp := F.pos.trans_eq hA
  have h0 := (_root_.map_ne_zero v).mp hp.ne'
  have hp' := (zero_lt_one.trans hB).trans_eq hb.symm
  have h0' := (_root_.map_ne_zero v).mp hp'.ne'
  have hz : v trueParam<v A*v B := hA.symm.trans_lt (lt_mul_of_one_lt_right F.pos hB)
  have hα' : v (a/trueParam)≤1 := by
    rw [map_div₀];exact (div_le_one₀ hp).mpr (F.alpha.trans hA.le)
  refine second_single_rank q true (a/trueParam) z.d r hα' hd hr ?_
  intro K
  let S := secondGenerated q K
  dsimp only
  intro ha hd' hr' h24 h28 h30
  have h26 : y 26∈S := (second_single_mid q hq A B F hd hj K hd' h28).2 hA hB hb ha h30
  have lost (j : Fin 31) : y j/b∈S := by
    refine secondGenerated_small q K _ ?_
    have hu : v (y j)=1 := secondAdic_trueLabels_unit q j
    rw [map_div₀,hu,div_lt_one₀ hp',hb]
    exact hB
  have hh := second_single_project q A B F hd flat r h6 h5 K trueParam b hA.symm hb hz
  change a/trueParam∈S → b/b∈S → _ at hh
  rw [div_self h0'] at hh
  simp only [mul_div_cancel_right₀ _ h0] at hh
  have hproj := hh ha S.one_mem hr' hd' h24 h28 h30 (lost 29)
    h26 (lost 25) (Or.inr ⟨hB,hb,lost 21,lost 17⟩)
  exact ⟨h26,hproj.1,hproj.2.2.1,hproj.2.2.2.1⟩

theorem second_deep_retains (q : SecondActualPrime) (hq : secondGood q)
    (A B : PencilSource) (F : SecondFarFrame q A B)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : (secondV q secondOriginalEvenRow.t)^2<secondV q secondOriginalEvenRow.c) :
    let v := secondV q
    let z := secondOriginalEvenRow
    v secondFiniteActualH.snd<v A*v B ∧ v A=v trueParam ∧ v B=1 ∧ v (z.t^2/z.c)<v z.x := by
  let v := secondV q
  let z := secondOriginalEvenRow
  rcases second_deep_scales q hq A B F hd ht hc with h|⟨_,hx,side⟩
  · exact h
  exfalso
  have hδ : v (z.t^2/z.c)≤1 := by
    rw [map_div₀,map_pow]
    exact (div_le_one₀ ((pow_pos (zero_lt_one.trans ht) 2).trans hc)).mpr hc.le
  obtain ⟨hα,hβ⟩ := second_far_forced q A B F hδ
  obtain ⟨r,hr,h6,h5,_⟩ := second_deep_proportion q A B F hd ht hc hx
  obtain ⟨hf,hg,_,_,hk,hj⟩ := second_far_deep q A B F hd ht hc
  obtain ⟨hd6,hd5,_⟩ := second_deep_cut_delta q A B F hd ht hc
  have hδ' : v (z.t^2/z.c)<1 := by
    rw [map_div₀,map_pow]
    exact (div_lt_one₀ ((pow_pos (zero_lt_one.trans ht) 2).trans hc)).mpr hc
  have h5' := v.map_add_lt (hd5.trans_lt (mul_lt_of_lt_one_left (zero_lt_one.trans_le F.big) hδ')) h5
  rw [sub_add_sub_cancel] at h5'
  refine second_single_impossible q hq A B F.bounds hd ⟨hf,hg,hk,hj⟩ r hr (by rw [hd6];exact h6) h5' ?_
  rcases side with ⟨hA,hB⟩|⟨hA,hB⟩
  · exact Or.inl ⟨hA,hB,F.alpha.eq_or_lt.resolve_right (fun h' => hA.ne (hα h').symm)⟩
  exact Or.inr ⟨hA,hB,F.beta.eq_or_lt.resolve_right (fun h' => hB.ne (hβ h').symm)⟩

#print axioms second_single_impossible
#print axioms second_deep_retains

end
end MultiplicationBudget.BReflection.Semilinear
