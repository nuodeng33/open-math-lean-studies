import SecondPoleLinkTenLabels
import SecondPoleLinkFourSix
import SecondPoleLinkSharp
import SecondOriginalGap

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 4400000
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
local instance : Algebra ℚ (DualNumber PencilSource) := secondDualRatAlgebra PencilSource

theorem second_tenth_coefficients (q : SecondActualPrime) (A B : PencilSource)
    (hA0 : A≠0) (hB0 : B≠0)
    (hA : secondV q A≤1) (hParam : secondV q trueParam≤secondV q A)
    (hB : 1≤secondV q B)
    (ha : secondV q secondOriginalEvenRow.a≤secondV q A)
    (hb : secondV q secondOriginalOddRow.b≤secondV q B)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤secondV q A)
    (hg : secondV q secondOriginalOddRow.g≤secondV q B)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : secondV q secondOriginalEvenRow.t<secondV q secondOriginalEvenRow.c)
    (hs : secondV q (secondOriginalEvenRow.c/secondOriginalEvenRow.t^2*secondOriginalEvenRow.s)≤
      secondV q A)
    (hr : secondV q (secondOriginalEvenRow.c/secondOriginalEvenRow.t^2*secondOriginalOddRow.r)≤
      secondV q B)
    (μ M N : PencilSource)
    (hμ : secondV q μ<1) (hM : 0<secondV q M) (hN : 0<secondV q N)
    (hM' : secondV q M<1)
    (hμA : secondV q μ*secondV q A≤secondV q M) (hμB : secondV q μ*secondV q B≤secondV q N)
    (hπ : secondV q (secondOriginalEvenRow.t/secondOriginalEvenRow.c)≤secondV q μ)
    (hσ : secondV q (secondOriginalEvenRow.c/secondOriginalEvenRow.t^2)≤secondV q μ)
    (hα : secondV q actualSecondShiftedA≤secondV q M)
    (hβ : secondV q secondFiniteShiftedB≤secondV q N)
    (hMN : secondV q trueParam≤secondV q M*secondV q N)
    (hη : secondV q μ*secondV q (secondOriginalEvenRow.x*secondFiniteActualH.snd)≤
      secondV q M*secondV q N)
    (hj : secondV q μ*secondV q secondFiniteActualH1.snd≤secondV q M*secondV q N) :
    let v := secondV q
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    let a := actualSecondShiftedA
    let b := secondFiniteShiftedB
    let s := z.c/z.t^2*z.s
    let r := z.c/z.t^2*u.r
    let π := z.t/z.c
    let σ := z.c/z.t^2
    ∃ e, z.x*secondFiniteActualH.snd=3*e ∧
      v (tenLeading π σ a b z.f u.g s r (trueParam*secondN) e secondFiniteActualH1.snd
        (trueParam*Q secondTrueY false) (Q secondTrueY true))<v M*v N := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let T := sectionT Y w
  let P := pOf Y T
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let g := secondFiniteValGrade v (v A) (v B) hA
  let π := z.t/z.c
  let σ := z.c/z.t^2
  let p : DualNumber PencilSource := ⟨π,0⟩
  let x : DualNumber PencilSource := ⟨σ*z.s,0⟩
  let y : DualNumber PencilSource := ⟨0,σ*u.r⟩
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have ht0 : z.t≠0 := (_root_.map_ne_zero v).mp (zero_lt_one.trans ht).ne'
  have hc0 : z.c≠0 := (_root_.map_ne_zero v).mp (zero_lt_one.trans (ht.trans hc)).ne'
  have hp : g.pure 0 p := by
    change p.snd=0 ∧ v (z.t/z.c)≤1
    exact ⟨rfl,by rw [map_div₀];exact (div_le_one₀ (zero_lt_one.trans (ht.trans hc))).mpr hc.le⟩
  have hx : g.pure 2 x := ⟨rfl,hs⟩
  have hy' : g.pure 1 y := ⟨rfl,hr⟩
  obtain ⟨_,_,_,_,_,_,ht',_,hc',hs',hr'⟩ := second_original_colors
  have hcp : w.c*p=w.t := by
    apply TrivSqZeroExt.ext
    · change z.c*(z.t/z.c)=z.t
      field_simp
    change w.c.fst*0+w.c.snd*π=w.t.snd
    rw [hc',ht',mul_zero,zero_mul,zero_add]
  have hs₀ : w.t*(p*x)=w.s := by
    apply TrivSqZeroExt.ext
    · change z.t*(π*(σ*z.s))=z.s
      unfold π σ
      field_simp
    change w.t.fst*(π*0+0*(σ*z.s))+w.t.snd*(π*(σ*z.s))=w.s.snd
    rw [ht',hs']
    ring
  have hr₀ : w.t*(p*y)=w.r := by
    apply TrivSqZeroExt.ext
    · change w.t.fst*(π*0)=w.r.fst
      rw [hr',mul_zero,mul_zero]
    change z.t*(π*(σ*u.r)+0*0)+w.t.snd*(π*0)=u.r
    rw [ht',zero_mul,zero_mul,add_zero,add_zero]
    unfold π σ
    field_simp
  have htT : SectionOK Y w T := sectionT_ok hy _
  have h₉ : P.coeff 9=V.coeff 6*P.coeff 11 := by
    change (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11
    rw [htT.P9,htT.P11,mul_assoc]
  let e := P.coeff 11
  let O := Y%ₘT
  let J := 2*L.coeff 3+e-2*W.coeff 1*w.f-2*W.coeff 2*w.g
  let A' := 2*W.coeff 2-V.coeff 6
  let B' := 2*W.coeff 1-V.coeff 5
  obtain ⟨hT,hO,hV,hP,hW,hL⟩ := second_undisplaced_grade q A B hA0 hB0 hA hParam hB ha hb hd hf hg

  obtain ⟨h₀,hQ,h₁,hE⟩ := ten_aux_grade g hT hV hW hP hL hO hx hy' hp
  have hz : tenCut V W (Y%ₘdFactor T W w.t w.c (w.t*(p*x)) (w.t*(p*y)))=0 := by
    rw [hs₀,hr₀]
    exact second_cut_ten_zero
  have h := corrected_ten hy htT.cent htT.L7 htT.P10 h₉ w.t w.c p x y hcp
  dsimp only at h
  rw [hz] at h
  have hf₀ : L.coeff 6=w.f := htT.L6
  have hg₀ : L.coeff 5=w.g := htT.L5
  have htJ : tenJ W P L=J := by rw [tenJ,hf₀,hg₀]
  have raw := scalar_cut_ten p w.t w.c A' B' (L.coeff 6) (L.coeff 5) x y e (tenJ W P L)
    (tenCut V W O) (tenCut V W (lowOne T V W P (p*x) (p*y)))
    (tenCut V W (tenBase V W P L)) (tenCut V W (tenErr T V W P L p x y))
    (tenCut V W P) (tenTop V W) (tenR V W) (tenS V W)
    rfl ht' hc'
  let Z := sectionT Y {w with x:=0}
  obtain ⟨hh,hv,hw,hl,h7⟩ := zero_section_shifts hy w
  change hOf Y T=hOf Y Z at hh
  change V=vOf Y Z at hv
  change W=wOf Y Z at hw
  have he : e=w.x*hOf Y Z := by rw [←hh];exact htT.P11
  have hJ : J=2*secondFiniteActualH1 := by
    change L.coeff 3=(lOf Y Z).coeff 3-half (w.x*hOf Y Z) at hl
    unfold J
    rw [hl,hw,he]
    change 2*((lOf Y Z).coeff 3-half (w.x*hOf Y Z))+w.x*hOf Y Z-
      2*(wOf Y Z).coeff 1*w.f-2*(wOf Y Z).coeff 2*w.g=
      2*((lOf Y Z).coeff 3-(wOf Y Z).coeff 2*w.g-(wOf Y Z).coeff 1*w.f)
    linear_combination -(two_half (w.x*hOf Y Z))
  have hslot (k : Fin 31) : Y.coeff k.val=secondDualTargetLabels secondOriginalTargetLabels k := by
    simp only [Y,secondOriginalDualTarget,NormalB.target,coeff_add,coeff_X_pow,
      NormalB.series_get,show ¬k.val=32 by omega,ite_false,zero_add]
  have h30 : Y.coeff 30=(⟨secondOriginalTargetLabels 30,0⟩:DualNumber PencilSource) := hslot 30
  have h29 : Y.coeff 29=(⟨0,secondOriginalTargetLabels 29⟩:DualNumber PencilSource) := hslot 29
  have hA' : A'.fst=8*actualSecondShiftedA := by
    obtain ⟨v6,_,w2,_,_⟩ := actual_second_H_constant hy w
    change V.coeff 6=Y.coeff 30-2*w.a at v6
    change W.coeff 2=3*w.a-Y.coeff 30 at w2
    unfold A'
    rw [w2,v6,h30,actualSecondShiftedA,map_div₀,map_ofNat,map_ofNat]
    change 2*(3*z.a-secondOriginalTargetLabels 30)-
      (secondOriginalTargetLabels 30-2*z.a)=8*(z.a-3/8*secondOriginalTargetLabels 30)
    ring
  have hB' : B'.snd=8*secondFiniteShiftedB := by
    obtain ⟨_,v5,_,w1,_⟩ := actual_second_H_constant hy w
    change V.coeff 5=Y.coeff 29-2*w.b at v5
    change W.coeff 1=3*w.b-Y.coeff 29 at w1
    unfold B'
    rw [w1,v5,h29,secondFiniteShiftedB,map_div₀,map_ofNat,map_ofNat]
    change 2*(3*u.b+0*w.b.fst-secondOriginalTargetLabels 29)+
      0*(3*w.b-⟨0,secondOriginalTargetLabels 29⟩).fst-
      (secondOriginalTargetLabels 29-(2*u.b+0*w.b.fst))=8*(u.b-3/8*secondOriginalTargetLabels 29)
    ring
  have hA₀ : A'.snd=0 := by
    have hw0 : (W.coeff 2).snd=0 := (hW 2).1
    have hv0 : (V.coeff 6).snd=0 := (hV 6).1
    change 2*(W.coeff 2).snd+0*(W.coeff 2).fst-(V.coeff 6).snd=0
    rw [hw0,hv0]
    ring
  have hB₀ : B'.fst=0 := by
    have hw0 : (W.coeff 1).fst=0 := (hW 1).1
    have hv0 : (V.coeff 5).fst=0 := (hV 5).1
    change 2*(W.coeff 1).fst-(V.coeff 5).fst=0
    rw [hw0,hv0]
    ring
  have he0 : e.fst=0 := (hP 11).1
  have hH : 3*hOf Y Z=secondFiniteActualH :=
    (actual_second_H_constant hy {w with x:=0}).2.2.2.2
  have hξ : z.x*secondFiniteActualH.snd=3*e.snd := by
    have h' : w.x*secondFiniteActualH=3*e := by rw [he,←hH];ring
    have hh' := congrArg TrivSqZeroExt.snd h'
    change z.x*secondFiniteActualH.snd+w.x.snd*secondFiniteActualH.fst=
      3*e.snd+0*e.fst at hh'
    rw [show w.x.snd=0 from secondFiniteActualX_snd_zero,zero_mul,zero_mul,add_zero,add_zero] at hh'
    exact hh'
  have htop30 : top30 V W=Y.coeff 30 := by
    obtain ⟨v6,_,w2,_,_⟩ := actual_second_H_constant hy w
    change V.coeff 6=Y.coeff 30-2*w.a at v6
    change W.coeff 2=3*w.a-Y.coeff 30 at w2
    rw [top30,v6,w2]
    ring
  have htop29 : top29 V W=Y.coeff 29 := by
    obtain ⟨_,v5,_,w1,_⟩ := actual_second_H_constant hy w
    change V.coeff 5=Y.coeff 29-2*w.b at v5
    change W.coeff 1=3*w.b-Y.coeff 29 at w1
    rw [top29,v5,w1]
    ring
  have h28 : Y.coeff 28=(⟨secondOriginalTargetLabels 28,0⟩:DualNumber PencilSource) := hslot 28
  have h27 : Y.coeff 27=(⟨0,secondOriginalTargetLabels 27⟩:DualNumber PencilSource) := hslot 27
  have h26 : Y.coeff 26=(⟨secondOriginalTargetLabels 26,0⟩:DualNumber PencilSource) := hslot 26
  have h25 : Y.coeff 25=(⟨0,secondOriginalTargetLabels 25⟩:DualNumber PencilSource) := hslot 25
  have h30a : (top30 V W).fst=secondOriginalTargetLabels 30 := by rw [htop30,h30];rfl
  have h30b : (top30 V W).snd=0 := by rw [htop30,h30];rfl
  have h29a : (top29 V W).fst=0 := by rw [htop29,h29];rfl
  have h29b : (top29 V W).snd=secondOriginalTargetLabels 29 := by rw [htop29,h29];rfl
  have h27a : (Y.coeff 27).fst=0 := by rw [h27];rfl
  have h27b : (Y.coeff 27).snd=secondOriginalTargetLabels 27 := by rw [h27];rfl
  have h28a : (Y.coeff 28).fst=secondOriginalTargetLabels 28 := by rw [h28];rfl
  have h26a : (Y.coeff 26).fst=secondOriginalTargetLabels 26 := by rw [h26];rfl
  have h25b : (Y.coeff 25).snd=secondOriginalTargetLabels 25 := by rw [h25];rfl
  have h₃ : v (3:PencilSource)=1 := secondAdic_nat_unit q 3 (by decide)
  have he' : v μ*v e.snd≤v M*v N := by
    change v μ*v (z.x*secondFiniteActualH.snd)≤v M*v N at hη
    rwa [hξ,map_mul,h₃,one_mul] at hη
  obtain ⟨hc₀,hc₁,hc₂⟩ := second_ten_labels
  have hm : v (trueParam*secondN)≤v M*v N := by
    obtain ⟨hN',_,_⟩ := second_intermediate_units q
    rw [map_mul,hN',mul_one]
    exact hMN
  obtain ⟨htop,hR,hS⟩ := ten_readout hy htT.cent htT.L7
  have hZ := ten_top_scalar A' B' (Y.coeff 27) (top30 V W) (top29 V W) (tenTop V W)
    hA₀ hB₀ h30b h29a htop
  rw [hA',hB',h27b,h30a,h29b,hc₀] at hZ
  have hZ' : 3*(tenTop V W).snd=8*(trueParam*secondN)-192*actualSecondShiftedA*secondFiniteShiftedB := by
    linear_combination hZ
  have hR' := ten_r_scalar (tenR V W) (L.coeff 6) (Y.coeff 26) (top30 V W) (Y.coeff 28)
    (V.coeff 6) (V.coeff 5) (V.coeff 4) (W.coeff 2) (W.coeff 1) (W.coeff 0)
    (hV 5).1 (hW 1).1 hR
  have hS' := ten_s_scalar (tenS V W) (L.coeff 5) (Y.coeff 25) (top29 V W) (Y.coeff 28)
    (V.coeff 6) (V.coeff 5) (V.coeff 4) (W.coeff 2) (W.coeff 1) (W.coeff 0) (Y.coeff 27)
    h29a (hV 5).1 (hW 1).1 h27a hS
  rw [hf₀,h26a,h30a,h28a] at hR'
  rw [hg₀,h25b,h29b,h28a,h27b] at hS'
  have h30' : v (top30 V W).fst=v trueParam := by
    rw [h30a,secondAdic_target_exact,show dst₂ (30:Fin 31)%2=1 by decide,pow_one]
  have h29' : v (top29 V W).snd=1 := by
    rw [h29b,secondAdic_target_exact,show dst₂ (29:Fin 31)%2=0 by decide,pow_zero]
  have h27' : v (secondOriginalTargetLabels 27)≤1 := by
    rw [secondAdic_target_exact,show dst₂ (27:Fin 31)%2=1 by decide,pow_one]
    exact (secondAdic_trueParam_small q).le
  have hX : 2*(W.coeff 2).fst-(V.coeff 6).fst=8*actualSecondShiftedA := hA'
  have hY : 2*(W.coeff 1).snd-(V.coeff 5).snd=8*secondFiniteShiftedB := by
    change 2*(W.coeff 1).snd+0*(W.coeff 1).fst-(V.coeff 5).snd=_ at hB'
    rw [zero_mul,add_zero] at hB'
    exact hB'
  have htop' : 3*(V.coeff 6).fst+2*(W.coeff 2).fst=(top30 V W).fst := rfl
  obtain ⟨hVX,hWG⟩ := ten_lead_small v actualSecondShiftedA (top30 V W).fst
    (V.coeff 6).fst (W.coeff 2).fst (secondAdic_nat_unit q 4 (by decide))
    (secondAdic_nat_unit q 8 (by decide)) (hα.trans_lt hM') (h30'.trans_lt (secondAdic_trueParam_small q)) hX htop'
  let Δ := top30 V W*(L.coeff 3-e)+L.coeff 6*
    (8*V.coeff 3-top30 V W*V.coeff 5-top29 V W*V.coeff 6)
  have hΔ : v Δ.snd≤v A*v B := by
    exact ten_correction_bound v A B (top30 V W) (top29 V W) (L.coeff 3) e (L.coeff 6)
      (V.coeff 3) (V.coeff 5) (V.coeff 6) h30b h29a (hL 6).1 hA (h30'.trans_le hParam)
      (h29'.trans_le hB) (hL 3).2 (hP 11).2 (hL 6).2 (hV 3).2 (hV 5).2 (hV 6).2
  have hL6 : L.natDegree ≤ 6 :=
    degree_drop_of_coeff (show L.natDegree ≤ 7 from Nat.le_of_lt_succ (l_bound hy htT.cent))
      htT.L7 (by decide)
  have hD := ten_base_scalar A' B' e (L.coeff 6) (L.coeff 5) (W.coeff 0) (W.coeff 2)
    (W.coeff 1) (L.coeff 1) (L.coeff 2) (L.coeff 4) (tenJ W P L) (tenTop V W) Δ
    (tenCut V W (tenBase V W P L)) (top29 V W) hA₀ hB₀ (hW 0).1 (hW 2).1 (hW 1).1
    (hL 4).1 h29a (hL 5).1 (ten_base_exact (w_top hy htT.cent) hL6)
  have hJ' : (tenJ W P L).snd=2*secondFiniteActualH1.snd := by
    rw [htJ,hJ]
    change 2*secondFiniteActualH1.snd+0*secondFiniteActualH1.fst=2*secondFiniteActualH1.snd
    rw [zero_mul,add_zero]
  rw [hA',hB',hJ'] at hD
  have hrw := raw hA₀ hB₀ rfl rfl h
  rw [hA',hB',hJ'] at hrw
  have hdiv := divide_ten z.t z.c actualSecondShiftedA secondFiniteShiftedB (L.coeff 6).fst
    (L.coeff 5).snd (σ*z.s) (σ*u.r) e.snd secondFiniteActualH1.snd (tenCut V W O).snd
    (tenCut V W (lowOne T V W P (p*x) (p*y))).snd (tenCut V W (tenBase V W P L)).snd
    (tenCut V W (tenErr T V W P L p x y)).snd (tenCut V W P).snd
    (tenTop V W).snd (tenR V W).fst (tenS V W).snd ht0 hc0 hrw
  rw [hf₀,hg₀] at hD hdiv
  rw [show w.f.fst=z.f from rfl] at hR'
  rw [show w.g.snd=u.g from rfl] at hS'
  -- In these two statements the lowOne and tenBase terms still contain L
  -- as a polynomial, so the two selected coefficients are not rewritten there.
  refine ⟨e.snd,hξ,?_⟩
  exact ten_scalar_descent v π σ μ M N A B actualSecondShiftedA secondFiniteShiftedB
    z.f u.g (σ*z.s) (σ*u.r) (trueParam*secondN) e.snd secondFiniteActualH1.snd
    (trueParam*Q secondTrueY false) (Q secondTrueY true) (tenCut V W O).snd
    (tenCut V W (lowOne T V W P (p*x) (p*y))).snd (tenCut V W (tenBase V W P L)).snd
    (tenCut V W (tenErr T V W P L p x y)).snd (tenCut V W P).snd
    (tenTop V W).snd (tenR V W).fst (tenS V W).snd
    (V.coeff 6).fst (V.coeff 5).snd (V.coeff 4).fst (W.coeff 2).fst (W.coeff 1).snd
    (W.coeff 0).fst (L.coeff 1).snd (L.coeff 2).fst (L.coeff 4).fst Δ.snd (secondOriginalTargetLabels 27)
    h₃ hπ hσ hμ hM hN hμA hμB hB hα hβ hm he' hj hf hg hs hr h₀.2 h₁.2 hE.2 hQ.2
    (hV 6).2 hVX (hV 5).2 (hW 2).2 hWG (hW 1).2 (hV 4).2 (hW 0).2 h27'
    (hL 1).2 (hL 2).2 (hL 4).2 hΔ hX hY hD
    (by linear_combination hR'+hc₁)
    (by linear_combination hS'+hc₂) hZ' hdiv

#print axioms second_tenth_coefficients

end
end MultiplicationBudget.BReflection.Semilinear

