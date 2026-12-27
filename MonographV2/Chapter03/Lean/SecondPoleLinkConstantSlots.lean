import SecondPoleLinkShifted
import SecondPoleLinkSingleEnd
import SecondPoleLinkConstant

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial OrderedB BRowBridge
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 17000

variable {R : Type} [CommRing R] [Nontrivial R]

theorem constant_cut {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (hl : (lOf Y T).coeff 7=0) (h10 : (pOf Y T).coeff 10=0)
    (h9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11)
    (t c s r : R) (j : ℕ) (hj : j=3 ∨ j=5 ∨ j=6 ∨ j=7) :
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    let Z := fun c => Y%ₘdFactor T W t c s r
    cut V (Z 0) j-cut V (Z c) j =
      c*(cut V P j+2*t*L.coeff j-2*cut V (shiftPair s r*V) j-
          (if j=3 then t*P.coeff 11 else 0)) := by
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  let e := P.coeff 11
  let Z := fun c => Y%ₘdFactor T W t c s r
  let J := C (-(t*e))*X^3+C (-(s*e))*X+C (s^2-t*(P.coeff 8-V.coeff 5*e)-r*e)
  let U := shiftPair s r
  let B := C (3*t^2)*W+C (4*t)*U+C (2*t*c)+J
  have h : Z 0-Z c=C c*(P+C (2*t)*L-C 2*(U*V)-C c*V+B) := by
    have h₁ := (three_low_slots hy ht hl h10 h9 t 0 s r).2.2.2
    have h₂ := (three_low_slots hy ht hl h10 h9 t c s r).2.2.2
    dsimp only at h₁ h₂
    unfold Z
    rw [h₁,h₂]
    unfold B J e P W U L V
    simp only [small,dFactor,shiftPair,map_zero,map_mul,map_pow,map_ofNat]
    ring
  have hV : Centered V 8 := v_top hy ht
  have hW : Centered W 4 := w_top hy ht
  have hL : L.natDegree≤6 :=
    degree_drop_of_coeff (show L.natDegree≤7 from Nat.le_of_lt_succ (l_bound hy ht)) hl (by decide)
  have hU : U.natDegree≤2 := shiftPair_bound s r
  have hB : B.natDegree≤4 := by
    have hJ : J.natDegree≤3 := by unfold J;compute_degree!
    unfold B
    exact bound_add_same (bound_add_same (bound_add_same ((natDegree_C_mul_le ..).trans hW.degree.le)
      ((natDegree_C_mul_le ..).trans (by omega))) (by rw [natDegree_C];decide)) (by omega)
  have hB' : cut V B j= -(if j=3 then t*P.coeff 11 else 0) := by
    rw [cut,show B.coeff 8=0 from coeff_eq_zero_above hB (by decide),zero_mul,sub_zero]
    rcases hj with rfl|rfl|rfl|rfl
    · rw [show B=C (3*t^2)*W+C (4*t)*U+C (2*t*c)+J from rfl,
        coeff_add,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,
        show W.coeff 3=0 from hW.prev (by decide),coeff_eq_zero_above hU (by decide)]
      unfold J e
      rw [coeff_add,coeff_add,coeff_C_mul,coeff_C_mul]
      norm_num [coeff_X_pow,coeff_X,coeff_C]
      rw [←map_pow,coeff_C_of_ne_zero (by decide : (3:ℕ)≠0)]
    · rw [coeff_eq_zero_above hB (by decide)]
      norm_num
    · rw [coeff_eq_zero_above hB (by decide)]
      norm_num
    rw [coeff_eq_zero_above hB (by decide)]
    norm_num
  have hL' : cut V L j=L.coeff j := by
    rw [cut,show L.coeff 8=0 from coeff_eq_zero_above hL (by decide),zero_mul,sub_zero]
  have hv : cut V V j=0 := by rw [cut,hV.top,one_mul,sub_self]
  change cut V (Z 0) j-cut V (Z c) j=c*(cut V P j+2*t*L.coeff j-2*cut V (U*V) j-
    (if j=3 then t*P.coeff 11 else 0))
  rw [←cut_sub,h]
  simp only [cut_mul,cut_add,cut_sub,hB',hL',hv]
  ring

#print axioms constant_cut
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
local instance : Algebra ℚ (DualNumber PencilSource) := secondDualRatAlgebra PencilSource


structure SecondConstantBounds (q : SecondActualPrime) (A B : PencilSource) : Prop where
  hd : secondV q secondOriginalEvenRow.d≤1
  ht : secondV q secondOriginalEvenRow.t≤1
  hc : 1<secondV q secondOriginalEvenRow.c
  hs : secondV q (secondOriginalEvenRow.c*secondOriginalEvenRow.s)≤secondV q A
  hr : secondV q (secondOriginalEvenRow.c*secondOriginalOddRow.r)≤secondV q B
  eta : secondV q (secondOriginalEvenRow.x*secondFiniteActualH.snd)≤
    secondV q secondOriginalEvenRow.c⁻¹*(secondV q A*secondV q B)
  hk : secondV q secondFiniteActualH0.snd<secondV q A*secondV q B

theorem second_constant_quant (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondTopFrame q A B) (D : SecondConstantBounds q A B)
    (j : ℕ) (hj : j=3 ∨ j=5 ∨ j=6 ∨ j=7) :
    let v := secondV q
    let Y := secondOriginalDualTarget
    let T := sectionT Y secondOriginalDualRow
    let L := lOf Y T
    v (pureRead j (deepCut j)+2*secondOriginalEvenRow.t*pureRead j (L.coeff j))≤
      v secondOriginalEvenRow.c⁻¹*      (if j=3 ∨ j=7 then v A*v B else if j=6 then v A else v B) := by
  let v := secondV q
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let P := pOf Y T
  let L := lOf Y T
  let x := {w with c:=0}
  let g := secondFiniteValGrade v (v A) (v B) F.small.le
  let M := if j=3 ∨ j=7 then v A*v B else if j=6 then v A else v B
  have hY : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have hT : SectionOK Y w T := sectionT_ok hY _
  have hp := zero_lt_one.trans_le F.big
  let δ := secondOriginalEvenRow.c⁻¹
  have hA0 := (_root_.map_ne_zero v).mp F.pos.ne'
  have hB0 := (_root_.map_ne_zero v).mp hp.ne'
  obtain ⟨_,_,hV,_,hW,_⟩ := second_undisplaced_grade q A B hA0 hB0 F.small.le
    F.param F.big F.a F.b D.hd F.f F.g
  obtain ⟨_,_,_,_,_,_,ht,_,hc,hs,hr⟩ := second_original_colors
  have h₉ : P.coeff 9=V.coeff 6*P.coeff 11 := by
    change (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11
    rw [hT.P9,hT.P11,mul_assoc]
  have H := constant_cut hY hT.cent hT.L7 hT.P10 h₉ w.t w.c w.s w.r j hj
  have base (z : RowInput (DualNumber PencilSource)) :
      cut (secV Y z) (secR Y z) j=(secRsub Y z).coeff j := by
    rw [cut,secRsub,coeff_sub,coeff_C_mul,secBeta,finite_low_selected_C_coeff z j (by omega)]
  have hz : (secRsub Y w).coeff j=0 := by
    rcases hj with rfl|rfl|rfl|rfl
    · exact congrFun secondOriginalDual_rows_zero (10:Fin 11)
    · exact congrFun secondOriginalDual_rows_zero (9:Fin 11)
    · exact congrFun secondOriginalDual_rows_zero (8:Fin 11)
    exact congrFun secondOriginalDual_rows_zero (7:Fin 11)
  change cut (secV Y x) (secR Y x) j-cut (secV Y w) (secR Y w) j=
    w.c*(deepCut j+2*w.t*L.coeff j-2*cut V (shiftPair w.s w.r*V) j-
      (if j=3 then w.t*P.coeff 11 else 0)) at H
  rw [base x,base w,hz,sub_zero] at H
  have bound (y : DualNumber PencilSource) (hy : g.pure j y) : v (pureRead j y)≤M := by
    unfold M
    rcases hj with rfl|rfl|rfl|rfl
    · exact hy.2
    · exact hy.2
    · exact hy.2
    exact hy.2
  have hO : v (pureRead j ((secRsub Y x).coeff j))≤M := bound _
    (secondFinite_actual_low_grade q A B 0 F.small.le F.param F.big F.a F.b D.hd F.f F.g
      F.s F.r D.ht (by rw [map_zero];exact zero_le) F.eta.le j (by omega))
  have h₀ (y : DualNumber PencilSource) (hy : v (pureRead j (w.c*y))≤M) :
      v (pureRead j y)≤v δ*M := by
    rw [pureRead_mul j _ _ hc,map_mul] at hy
    unfold δ
    rw [map_inv₀,inv_mul_eq_div,le_div_iff₀ (zero_lt_one.trans D.hc),mul_comm]
    exact hy
  have hs' : g.pure 2 (w.c*w.s) := by
    refine ⟨?_,D.hs⟩
    change w.c.fst*w.s.snd+w.c.snd*w.s.fst=0
    rw [hs,hc,mul_zero,zero_mul,zero_add]
  have hr' : g.pure 1 (w.c*w.r) := by
    refine ⟨?_,?_⟩
    · rw [TrivSqZeroExt.fst_mul,hr,mul_zero]
    change v (w.c.fst*w.r.snd+w.c.snd*w.r.fst)≤v B
    rw [hc,zero_mul,add_zero];exact D.hr
  have hU : g.Good (shiftPair (w.c*w.s) (w.c*w.r)) :=
    g.good_add (g.mono hs') (by simpa only [pow_one] using g.mono hr')
  have hcut := bound _ (cut_good g hV (g.good_mul hU hV) j)
  rw [cut_scaled_pair] at hcut
  have h2 : v 2=1 := secondAdic_nat_unit q 2 (by decide)
  have h3 : v 3=1 := secondAdic_nat_unit q 3 (by decide)
  have h₂ : v (pureRead j (2*cut V (shiftPair w.s w.r*V) j))≤v δ*M := by
    rw [pureRead_mul j _ _ (by rfl)]
    change v (2*pureRead j (cut V (shiftPair w.s w.r*V) j))≤v δ*M
    rw [map_mul,h2,one_mul];exact h₀ _ hcut
  have h₃ : v (pureRead j (if j=3 then w.t*P.coeff 11 else 0))≤v δ*M := by
    by_cases h : j=3
    · subst j
      obtain ⟨_,_,_,_,hξ,_⟩ := second_dual_heads (hW 2).1 (hW 1).1 (hV 6).1 (hV 5).1
      have hh := D.eta
      rw [hξ,map_mul,h3,one_mul] at hh
      rw [ite_eq_left rfl,pureRead_mul 3 _ _ ht,map_mul]
      exact (mul_le_of_le_one_left zero_le D.ht).trans hh
    rw [ite_eq_right h,map_zero,map_zero];exact zero_le
  rw [H] at hO
  have h := v.map_add_le (v.map_add_le (h₀ _ hO) h₃) h₂
  rw [←map_add,←map_add,sub_add_cancel,sub_add_cancel,map_add,
    pureRead_mul j (2*w.t) _ (by
      change 2*w.t.snd+0*w.t.fst=0
      rw [ht,mul_zero,zero_mul,zero_add])] at h
  exact h

theorem second_constant_lowers (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondTopFrame q A B) (D : SecondConstantBounds q A B)
    (j : ℕ) (hj : j=3 ∨ j=5 ∨ j=6 ∨ j=7) :
    let v := secondV q
    let Y := secondOriginalDualTarget
    let T := sectionT Y secondOriginalDualRow
    let L := lOf Y T
    v (pureRead j (deepCut j)+2*secondOriginalEvenRow.t*pureRead j (L.coeff j))<
      (if j=3 ∨ j=7 then v A*v B else if j=6 then v A else v B) := by
  have hδ : secondV q secondOriginalEvenRow.c⁻¹<1 := by
    rw [map_inv₀];exact inv_lt_one_of_one_lt₀ D.hc
  apply (second_constant_quant q A B F D j hj).trans_lt
  apply mul_lt_of_lt_one_left _ hδ
  have hp := zero_lt_one.trans_le F.big
  split
  · exact mul_pos F.pos hp
  split
  · exact F.pos
  exact hp

#print axioms SecondConstantBounds
#print axioms second_constant_quant
#print axioms second_constant_lowers




theorem second_constant_pure_quant (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondTopFrame q A B) (D : SecondConstantBounds q A B) :
    let v := secondV q
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    v ((deepCut 6).fst+2*z.t*z.f)≤v z.c⁻¹*v A ∧ v ((deepCut 5).snd+2*z.t*u.g)≤v z.c⁻¹*v B ∧
      v ((secondPureIntercept.coeff 6).fst+2*z.t*z.f)≤v z.c⁻¹*v A ∧
      v ((secondPureIntercept.coeff 5).snd+2*z.t*u.g)≤v z.c⁻¹*v B := by
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let T := sectionT Y w
  let L := lOf Y T
  let z := secondOriginalEvenRow
  let v := secondV q
  have hY : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have hT : SectionOK Y w T := sectionT_ok hY _
  have h₆ := second_constant_quant q A B F D 6 (by decide)
  have h₅ := second_constant_quant q A B F D 5 (by decide)
  change v ((deepCut 6).fst+2*z.t*(L.coeff 6).fst)≤v z.c⁻¹*v A at h₆
  change v ((deepCut 5).snd+2*z.t*(L.coeff 5).snd)≤v z.c⁻¹*v B at h₅
  rw [show L.coeff 6=w.f from hT.L6] at h₆
  rw [show L.coeff 5=w.g from hT.L5] at h₅
  obtain ⟨h6,h5,_⟩ := second_top_cut_delta q A B F D.hd z.c⁻¹ D.eta
  refine ⟨h₆,h₅,by rw [←h6];exact h₆,?_⟩
  have h := v.map_sub_le h₅ h5
  rw [show (deepCut 5).snd+2*z.t*w.g.snd-((deepCut 5).snd-(secondPureIntercept.coeff 5).snd)=
    (secondPureIntercept.coeff 5).snd+2*z.t*w.g.snd by ring] at h
  exact h

theorem second_constant_pure (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondTopFrame q A B) (D : SecondConstantBounds q A B) :
    let v := secondV q
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    v ((deepCut 6).fst+2*z.t*z.f)<v A ∧ v ((deepCut 5).snd+2*z.t*u.g)<v B ∧
      v ((secondPureIntercept.coeff 6).fst+2*z.t*z.f)<v A ∧
      v ((secondPureIntercept.coeff 5).snd+2*z.t*u.g)<v B := by
  have hδ : secondV q secondOriginalEvenRow.c⁻¹<1 := by
    rw [map_inv₀];exact inv_lt_one_of_one_lt₀ D.hc
  obtain ⟨a,b,c,d⟩ := second_constant_pure_quant q A B F D
  have ha := mul_lt_of_lt_one_left F.pos hδ
  have hb := mul_lt_of_lt_one_left (zero_lt_one.trans_le F.big) hδ
  exact ⟨a.trans_lt ha,b.trans_lt hb,c.trans_lt ha,d.trans_lt hb⟩

#print axioms second_constant_pure_quant

theorem second_constant_mix_quant (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondTopFrame q A B) (D : SecondConstantBounds q A B) :
    let v := secondV q
    let z := secondOriginalEvenRow
    v (3*squareMixedIntercept.snd+2*z.t*deepEntry)≤v z.c⁻¹*(v A*v B) := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let a := actualSecondShiftedA
  let b := secondFiniteShiftedB
  let M := v A*v B
  let δ := z.c⁻¹

  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let P := pOf Y T
  let L := lOf Y T
  let e := P.coeff 11
  let j := secondFiniteActualH1.snd
  let p := (deepCut 6).fst
  let r := (deepCut 5).snd
  let d := (deepCut 3).snd
  let l := (L.coeff 3).snd
  let y := secondOriginalTargetLabels 30
  let m := secondOriginalTargetLabels 29
  have hY : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have hT : SectionOK Y w T := sectionT_ok hY _
  have hp := zero_lt_one.trans_le F.big
  have hA0 := (_root_.map_ne_zero v).mp F.pos.ne'
  have hB0 := (_root_.map_ne_zero v).mp hp.ne'
  obtain ⟨_,_,hV,_,hW,_⟩ := second_undisplaced_grade q A B hA0 hB0 F.small.le
    F.param F.big F.a F.b D.hd F.f F.g
  obtain ⟨ha,hb,_,_,hξ,hJ,_,_,h30,h30',h29,h29',_⟩ :=
    second_dual_heads (hW 2).1 (hW 1).1 (hV 6).1 (hV 5).1
  change z.x*secondFiniteActualH.snd=3*e.snd at hξ
  have hL : 8*l-y*u.g-m*z.f=8*j-4*e.snd+24*(a*u.g+b*z.f) := by
    change (tenJ W P L).snd=2*j at hJ
    rw [tenJ,show L.coeff 6=w.f from hT.L6,show L.coeff 5=w.g from hT.L5] at hJ
    change (top30 V W).fst=y at h30
    change (top29 V W).snd=m at h29'
    rw [←h30,←h29']
    change 2*(W.coeff 2).fst-(V.coeff 6).fst=8*a at ha
    change 2*(W.coeff 1).snd+0*(W.coeff 1).fst-(V.coeff 5).snd=8*b at hb
    obtain ⟨_,_,_,hf,hg,_⟩ := second_original_colors
    change w.f.snd=0 at hf
    change w.g.fst=0 at hg
    change 2*l+0*(L.coeff 3).fst+e.snd-
      (2*(W.coeff 1).fst*w.f.snd+(2*(W.coeff 1).snd+0*(W.coeff 1).fst)*z.f)-
      (2*(W.coeff 2).fst*u.g+(2*(W.coeff 2).snd+0*(W.coeff 2).fst)*w.g.fst)=2*j at hJ
    rw [hf,hg] at hJ
    change 8*l-(3*(V.coeff 6).fst+2*(W.coeff 2).fst)*u.g-
      (3*(V.coeff 5).snd+0*(V.coeff 5).fst+(2*(W.coeff 1).snd+0*(W.coeff 1).fst))*z.f=_
    linear_combination 4*hJ+3*u.g*ha+3*z.f*hb
  have hC : (tenCut V W P).snd=8*d-y*r-m*p := by
    rw [tenCut]
    change 8*d+0*(deepCut 3).fst-
      ((top30 V W).fst*r+(top30 V W).snd*(deepCut 5).fst)-
      ((top29 V W).fst*(deepCut 6).snd+(top29 V W).snd*p)=_
    rw [h30,h30',h29,h29']
    change 8*d+0*(deepCut 3).fst-(y*r+0*(deepCut 5).fst)-(0*(deepCut 6).snd+m*p)=_
    ring
  have vy : v y≤v A := by
    unfold y
    rw [secondAdic_target_exact,show dst₂ (30:Fin 31)%2=1 by decide,pow_one];exact F.param
  have vm : v m≤v B := by
    unfold m
    rw [secondAdic_target_exact,show dst₂ (29:Fin 31)%2=0 by decide,pow_zero];exact F.big
  have small (n : ℕ) (hn : n≠0) (x : PencilSource) (h : v x≤v δ*M) : v (n*x)≤v δ*M := by
    rw [map_mul,show v n=1 from secondAdic_nat_unit q n hn,one_mul];exact h
  obtain ⟨h₆,h₅,_⟩ := second_constant_pure_quant q A B F D
  have h₃ : v (d+2*z.t*l)≤v δ*M := second_constant_quant q A B F D 3 (by decide)
  have h₄ : v (y*(r+2*z.t*u.g))≤v δ*M := by
    rw [map_mul]
    refine (mul_le_mul vy h₅ zero_le zero_le).trans ?_
    unfold M δ
    rw [mul_left_comm]
  have h₇ : v (m*(p+2*z.t*z.f))≤v δ*M := by
    rw [map_mul]
    refine (mul_le_mul vm h₆ zero_le zero_le).trans ?_
    unfold M δ
    rw [mul_left_comm,mul_comm (v B)]
  have hc := v.map_sub_le (v.map_sub_le (small 8 (by decide) _ h₃) h₄) h₇
  have h₉ : v ((tenCut V W P).snd+2*z.t*(8*j-4*e.snd+24*(a*u.g+b*z.f)))≤v δ*M := by
    rw [hC]
    convert hc using 2
    linear_combination -2*z.t*hL
  have hh := (second_top_cut_delta q A B F D.hd z.c⁻¹ D.eta).2.2
  have h := v.map_sub_le h₉ hh
  have he : v (z.t*(z.x*secondFiniteActualH.snd))≤v δ*M := by
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le D.ht).trans D.eta
  have h' := v.map_sub_le (small 3 (by decide) _ h) (small 16 (by decide) _ he)
  change v (3*squareMixedIntercept.snd+2*z.t*(24*j+72*(a*u.g+b*z.f)-
    12*(z.x*secondFiniteActualH.snd)))≤v δ*M
  convert h' using 2
  linear_combination -8*z.t*hξ

theorem second_constant_mix_slope (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondTopFrame q A B) (D : SecondConstantBounds q A B)
    (hj : secondV q secondFiniteActualH1.snd<secondV q A*secondV q B) :
    let v := secondV q
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    let a := actualSecondShiftedA
    let b := secondFiniteShiftedB
    v (squareMixedIntercept.snd+48*z.t*(a*u.g+b*z.f))<v A*v B := by
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let v := secondV q
  let a := actualSecondShiftedA
  let b := secondFiniteShiftedB
  let j := secondFiniteActualH1.snd
  let η := z.x*secondFiniteActualH.snd
  let M := v A*v B
  have hδ : v z.c⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ D.hc
  have h := (second_constant_mix_quant q A B F D).trans_lt
    (mul_lt_of_lt_one_left (mul_pos F.pos (zero_lt_one.trans_le F.big)) hδ)
  have h₁ : v (2*z.t*(24*j-12*η))<M := by
    rw [map_mul,map_mul,show v 2=1 from secondAdic_nat_unit q 2 (by decide),one_mul]
    apply (mul_le_of_le_one_left zero_le D.ht).trans_lt
    apply v.map_sub_lt
    · rw [map_mul,show v 24=1 from secondAdic_nat_unit q 24 (by decide),one_mul];exact hj
    rw [map_mul,show v 12=1 from secondAdic_nat_unit q 12 (by decide),one_mul];exact F.eta
  change v (3*squareMixedIntercept.snd+2*z.t*(24*j+72*(a*u.g+b*z.f)-12*η))<M at h
  have h' := v.map_sub_lt h h₁
  rw [show 3*squareMixedIntercept.snd+2*z.t*(24*j+72*(a*u.g+b*z.f)-12*η)-2*z.t*(24*j-12*η)=
    3*(squareMixedIntercept.snd+48*z.t*(a*u.g+b*z.f)) by ring,map_mul,
    show v 3=1 from secondAdic_nat_unit q 3 (by decide),one_mul] at h'
  exact h'

#print axioms second_constant_mix_quant
#print axioms second_constant_pure
#print axioms second_constant_mix_slope

end
end MultiplicationBudget.BReflection.Semilinear
