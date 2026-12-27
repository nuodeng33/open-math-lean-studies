import SecondPoleLinkLowPair
import SecondPoleLinkFifth
import SecondFiniteGradedLow
import SecondFiniteDirectionScales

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


open SecondPole
local instance : Algebra ℚ (DualNumber PencilSource) := secondDualRatAlgebra PencilSource

theorem second_pair_general (q : SecondActualPrime) (A B : PencilSource)
    (hA0 : A≠0) (hB0 : B≠0)
    (hA : secondV q A≤1) (hParam : secondV q trueParam≤secondV q A)
    (hB : 1≤secondV q B)
    (ha : secondV q secondOriginalEvenRow.a≤secondV q A)
    (hb : secondV q secondOriginalOddRow.b≤secondV q B)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤secondV q A)
    (hg : secondV q secondOriginalOddRow.g≤secondV q B)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (π σ M : PencilSource) (hP : secondV q π≤1) (hM : secondV q M≤1)
    (hπ : π*σ=1/secondOriginalEvenRow.t) (hM' : secondOriginalEvenRow.c*π=secondOriginalEvenRow.t*M)
    (hs : secondV q (σ*secondOriginalEvenRow.s)≤secondV q A)
    (hr : secondV q (σ*secondOriginalOddRow.r)≤secondV q B)
    (j : ℕ) (hj : j=5 ∨ j=6) :
    let v := secondV q
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    let a := if j=6 then actualSecondShiftedA else secondFiniteShiftedB
    let b := if j=6 then z.s else u.r
    let f := if j=6 then z.f else u.g
    let D := if j=6 then A else B
    ∃ x₀ x₁ x₂ x₃ x₄ : PencilSource,
      v x₀≤v D ∧ v x₁≤v D ∧ v x₂≤v D ∧ v x₃≤v D ∧ v x₄≤v D ∧
      0=x₀+z.t*x₁+z.t^2*x₂-z.t^3*(8*a+3*(b/z.t))-z.c*x₃-2*z.c*z.t*f+2*z.t^2*x₄ := by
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
  let m : DualNumber PencilSource := ⟨M,0⟩
  let p : DualNumber PencilSource := ⟨π,0⟩
  let x : DualNumber PencilSource := ⟨σ*z.s,0⟩
  let y : DualNumber PencilSource := ⟨0,σ*u.r⟩
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have ht0 : z.t≠0 := (_root_.map_ne_zero v).mp (zero_lt_one.trans ht).ne'
  change π*σ=1/z.t at hπ
  have hp : g.pure 0 p := ⟨rfl,hP⟩
  have hm : g.pure 0 m := ⟨rfl,hM⟩
  have hx : g.pure 2 x := ⟨rfl,hs⟩
  have hy' : g.pure 1 y := ⟨rfl,hr⟩
  obtain ⟨_,_,_,_,_,_,ht',_,hc',hs',hr'⟩ := second_original_colors
  have hcp : w.c*p=w.t*m := by
    apply TrivSqZeroExt.ext
    · exact hM'
    change w.c.fst*0+w.c.snd*π=w.t.fst*0+w.t.snd*M
    rw [hc',ht',mul_zero,zero_mul,mul_zero,zero_mul]
  have hs₀ : w.t*(p*x)=w.s := by
    apply TrivSqZeroExt.ext
    · change z.t*(π*(σ*z.s))=z.s
      rw [←mul_assoc π σ,hπ]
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
    rw [←mul_assoc π σ,hπ]
    field_simp
  have htT : SectionOK Y w T := sectionT_ok hy _
  have h₉ : P.coeff 9=V.coeff 6*P.coeff 11 := by
    change (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11
    rw [htT.P9,htT.P11,mul_assoc]
  have heq : cut V (Y%ₘdFactor T W w.t w.c (w.t*(p*x)) (w.t*(p*y))) j=0 := by
    rw [hs₀,hr₀]
    have h : (secRsub Y w).coeff j=0 := by
      rcases hj with rfl|rfl
      · exact congrFun secondOriginalDual_rows_zero (9:Fin 11)
      exact congrFun secondOriginalDual_rows_zero (8:Fin 11)
    rw [secRsub,coeff_sub,coeff_C_mul,finite_low_selected_C_coeff w j (by omega)] at h
    exact h
  obtain ⟨hT,hO,hV,hP,hW,hL⟩ := second_undisplaced_grade q A B hA0 hB0 hA hParam hB ha hb hd hf hg
  obtain ⟨a,b,d,e,k,h₀,h₁,h₂,h₃,h₄,he⟩ := pair_cut_aux g hy htT.cent htT.L7 htT.P10 h₉
    hT hO hV hW hP hL w.t w.c p x y m hcp hm hp hx hy' j hj heq
  have bound (t : DualNumber PencilSource) (h : g.pure j t) :
      v (pureRead j t) ≤ v (if j=6 then A else B) := by
    rcases hj with rfl|rfl
    · exact h.2
    exact h.2
  refine ⟨_,_,_,_,_,bound a h₀,bound b h₁,bound d h₂,bound e h₃,bound k h₄,?_⟩
  have hu := pureRead_scale j w.t w.c ht' hc' (W.coeff (j-4)) ((shiftPair (p*x) (p*y)).coeff (j-4))
    (V.coeff j) (L.coeff j) a b d e k he

  have hsf : pureRead j (L.coeff j)=(if j=6 then z.f else u.g) := by
    rcases hj with rfl|rfl
    · change (L.coeff 5).snd=u.g
      rw [show L.coeff 5=w.g from htT.L5]
      rfl
    change (L.coeff 6).fst=z.f
    rw [show L.coeff 6=w.f from htT.L6]
    rfl
  have hsx : pureRead j ((shiftPair (p*x) (p*y)).coeff (j-4))=
      (if j=6 then z.s else u.r)/z.t := by
    rcases hj with rfl|rfl
    · have hr1 : (shiftPair (p*x) (p*y)).coeff 1=p*y := by
        rw [shiftPair,coeff_add,coeff_C_mul,coeff_C_mul]
        norm_num [coeff_X_pow,coeff_X]
      change ((shiftPair (p*x) (p*y)).coeff 1).snd=u.r/z.t
      rw [hr1]
      change π*(σ*u.r)+0*0=u.r/z.t
      rw [mul_zero,add_zero]
      rw [←mul_assoc π σ,hπ]
      field_simp
    have hs2 : (shiftPair (p*x) (p*y)).coeff 2=p*x := by
      rw [shiftPair,coeff_add,coeff_C_mul,coeff_C_mul]
      norm_num [coeff_X_pow,coeff_X]
    change ((shiftPair (p*x) (p*y)).coeff 2).fst=z.s/z.t
    rw [hs2]
    change π*(σ*z.s)=z.s/z.t
    rw [←mul_assoc π σ,hπ]
    field_simp
  have hslot (k : Fin 31) : Y.coeff k.val=secondDualTargetLabels secondOriginalTargetLabels k := by
    simp only [Y,secondOriginalDualTarget,NormalB.target,coeff_add,coeff_X_pow,
      NormalB.series_get,show ¬k.val=32 by omega,ite_false,zero_add]
  have h30 : Y.coeff 30=(⟨secondOriginalTargetLabels 30,0⟩:DualNumber PencilSource) := hslot 30
  have h29 : Y.coeff 29=(⟨0,secondOriginalTargetLabels 29⟩:DualNumber PencilSource) := hslot 29
  have hlead : 2*pureRead j (W.coeff (j-4))-pureRead j (V.coeff j)=
      8*(if j=6 then actualSecondShiftedA else secondFiniteShiftedB) := by
    obtain ⟨v6,v5,w2,w1,_⟩ := actual_second_H_constant hy w
    change V.coeff 6=Y.coeff 30-2*w.a at v6
    change V.coeff 5=Y.coeff 29-2*w.b at v5
    change W.coeff 2=3*w.a-Y.coeff 30 at w2
    change W.coeff 1=3*w.b-Y.coeff 29 at w1
    rcases hj with rfl|rfl
    · change 2*(W.coeff 1).snd-(V.coeff 5).snd=8*secondFiniteShiftedB
      rw [w1,v5,h29,secondFiniteShiftedB,map_div₀,map_ofNat,map_ofNat]
      change 2*(3*u.b+0*w.b.fst-secondOriginalTargetLabels 29)-
        (secondOriginalTargetLabels 29-(2*u.b+0*w.b.fst))=8*(u.b-3/8*secondOriginalTargetLabels 29)
      ring
    change 2*(W.coeff 2).fst-(V.coeff 6).fst=8*actualSecondShiftedA
    rw [w2,v6,h30,actualSecondShiftedA,map_div₀,map_ofNat,map_ofNat]
    change 2*(3*z.a-secondOriginalTargetLabels 30)-
      (secondOriginalTargetLabels 30-2*z.a)=8*(z.a-3/8*secondOriginalTargetLabels 30)
    ring
  have hcoef : 2*pureRead j (W.coeff (j-4))+
      3*((if j=6 then z.s else u.r)/z.t)-pureRead j (V.coeff j)=
      8*(if j=6 then actualSecondShiftedA else secondFiniteShiftedB)+
        3*((if j=6 then z.s else u.r)/z.t) := by linear_combination hlead
  rw [hsf,hsx,hcoef] at hu
  exact hu

theorem second_pair_coefficients (q : SecondActualPrime) (A B : PencilSource)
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
    (j : ℕ) (hj : j=5 ∨ j=6) :
    let v := secondV q
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    let a := if j=6 then actualSecondShiftedA else secondFiniteShiftedB
    let b := if j=6 then z.s else u.r
    let f := if j=6 then z.f else u.g
    let D := if j=6 then A else B
    ∃ x₀ x₁ x₂ x₃ x₄ : PencilSource,
      v x₀≤v D ∧ v x₁≤v D ∧ v x₂≤v D ∧ v x₃≤v D ∧ v x₄≤v D ∧
      0=x₀+z.t*x₁+z.t^2*x₂-z.t^3*(8*a+3*(b/z.t))-z.c*x₃-2*z.c*z.t*f+2*z.t^2*x₄ := by
  let z := secondOriginalEvenRow
  let v := secondV q
  have ht0 : z.t≠0 := (_root_.map_ne_zero v).mp (zero_lt_one.trans ht).ne'
  have hc0 : z.c≠0 := (_root_.map_ne_zero v).mp (zero_lt_one.trans (ht.trans hc)).ne'
  exact second_pair_general q A B hA0 hB0 hA hParam hB ha hb hd hf hg ht (z.t/z.c) (z.c/z.t^2)
    1 (by rw [map_div₀];exact (div_le_one₀ (zero_lt_one.trans (ht.trans hc))).mpr hc.le)
    (map_one v).le (by change z.t/z.c*(z.c/z.t^2)=1/z.t;field_simp)
    (by change z.c*(z.t/z.c)=z.t*1;field_simp) hs hr j hj

#print axioms second_pair_general
#print axioms second_pair_coefficients

end
end MultiplicationBudget.BReflection.Semilinear

