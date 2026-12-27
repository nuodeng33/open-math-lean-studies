import SecondPoleLinkScaling
import SecondPoleLinkFifth
import SecondOriginalGap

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

theorem second_actual_fourth (q : SecondActualPrime) (A B : PencilSource)
    (hA0 : A≠0) (hB0 : B≠0)
    (hA : secondV q A≤1) (hParam : secondV q trueParam≤secondV q A)
    (hB : 1≤secondV q B)
    (ha : secondV q secondOriginalEvenRow.a≤secondV q A)
    (hb : secondV q secondOriginalOddRow.b≤secondV q B)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤secondV q A)
    (hg : secondV q secondOriginalOddRow.g≤secondV q B) :
    let v := secondV q
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    ∃ h l e : PencilSource, v h≤v A*v B ∧ v l≤v A*v B ∧
      z.x*secondFiniteActualH.snd=3*e ∧
      0=h-z.t*secondFiniteActualH0.snd+z.s*l-z.c*e+2*z.s*u.r := by
  let v := secondV q
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let T := sectionT Y w
  let Z := sectionT Y {w with x:=0}
  let P := pOf Y T
  let V := vOf Y T
  let W := wOf Y T
  let O := Y%ₘT
  let e := P.coeff 11
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have ht : SectionOK Y w T := sectionT_ok hy _
  have h9 : P.coeff 9=V.coeff 6*P.coeff 11 := by
    change (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11
    rw [ht.P9,ht.P11,mul_assoc]
  obtain ⟨h,_⟩ := three_low_slots hy ht.cent ht.L7 ht.P10 h9 w.t w.c w.s w.r
  change (Y%ₘdFactor T W w.t w.c w.s w.r).coeff 11=O.coeff 11-
    w.t*(P.coeff 7-e*V.coeff 4)+w.s*e*W.coeff 2-w.c*e+2*w.s*w.r at h
  have h11 : (Y%ₘdFactor T W w.t w.c w.s w.r).coeff 11=0 :=
    second_actual_low_vanish 11 (Or.inr (Or.inr rfl))
  have h7 : P.coeff 7-e*V.coeff 4=secondFiniteActualH0 := by
    obtain ⟨hh,hv,_,_,h7⟩ := zero_section_shifts hy w
    change hOf Y T=hOf Y Z at hh
    change V=vOf Y Z at hv
    change P.coeff 7=secondFiniteActualH0+w.x*hOf Y Z*(vOf Y Z).coeff 4 at h7
    have he : e=w.x*hOf Y T := ht.P11
    rw [h7,he,hh,hv,add_sub_cancel_right]
  rw [h11,h7] at h
  obtain ⟨_,hO,_,hP,hW,_⟩ := second_undisplaced_grade q A B hA0 hB0 hA hParam hB ha hb hd hf hg
  have he0 : e.fst=0 := (hP 11).1
  have hW' : v (W.coeff 2).fst≤1 := (hW 2).2.trans hA
  obtain ⟨_,_,_,_,_,hx,ht',_,hc,hs,_⟩ := second_original_colors
  have heH : 3*e=w.x*secondFiniteActualH := by
    have hH : 3*hOf Y T=secondFiniteActualH := (actual_second_H_constant hy w).2.2.2.2
    rw [show e=w.x*hOf Y T from ht.P11,←hH]
    ring
  refine ⟨(O.coeff 11).snd,e.snd*(W.coeff 2).fst,e.snd,(hO 11).2,?_,?_,?_⟩
  · change v (e.snd*(W.coeff 2).fst)≤v A*v B
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le hW').trans (hP 11).2
  · have he := congrArg TrivSqZeroExt.snd heH
    change 3*e.snd+0*e.fst=w.x.fst*secondFiniteActualH.snd+w.x.snd*secondFiniteActualH.fst at he
    rw [hx,zero_mul,zero_mul,add_zero,add_zero] at he
    exact he.symm
  change w.t.snd=0 at ht'
  change w.s.snd=0 at hs
  change w.c.snd=0 at hc
  have h' := congrArg TrivSqZeroExt.snd h
  change 0=(O.coeff 11).snd-w.t.fst*secondFiniteActualH0.snd+
    w.s.fst*(e.snd*(W.coeff 2).fst)-w.c.fst*e.snd+2*w.s.fst*w.r.snd
  simp only [TrivSqZeroExt.snd_zero,TrivSqZeroExt.snd_add,TrivSqZeroExt.snd_sub,
    show ∀ u v : DualNumber PencilSource, (u*v).snd=u.fst*v.snd+u.snd*v.fst from fun _ _ => rfl,
    show ∀ u v : DualNumber PencilSource, (u*v).fst=u.fst*v.fst from fun _ _ => rfl,
    show (2:DualNumber PencilSource).fst=(2:PencilSource) from rfl,
    show (2:DualNumber PencilSource).snd=0 from rfl,he0,ht',hs,hc] at h'
  linear_combination h'

#print axioms second_actual_fourth

end
end MultiplicationBudget.BReflection.Semilinear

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

local instance : Algebra ℚ (DualNumber PencilSource) := secondDualRatAlgebra PencilSource

private theorem sixth_scalar {F : Type} [Field F]
    (O H W V K P L r s c t g e b : DualNumber F)
    (hr : r.fst=0) (hs : s.snd=0) (hc : c.snd=0) (ht : t.snd=0) (he : e.fst=0)
    (ha : 0=O-t^2*g+c*(2*r-H)-W*s^2+2*V*s*r-s*K-r*P+t*L+r*e*b) :
    2*c.fst*r.snd-t.fst^2*g.snd=c.fst*H.snd-O.snd-t.fst*L.snd+s.fst*K.snd+
      s.fst^2*W.snd+r.snd*(P.fst-2*V.fst*s.fst) := by
  have h := congrArg TrivSqZeroExt.snd ha
  simp only [pow_two,TrivSqZeroExt.snd_zero,TrivSqZeroExt.snd_add,
    TrivSqZeroExt.snd_sub,TrivSqZeroExt.fst_sub,
    show ∀ u v : DualNumber F, (u*v).snd=u.fst*v.snd+u.snd*v.fst from fun _ _ => rfl,
    show ∀ u v : DualNumber F, (u*v).fst=u.fst*v.fst from fun _ _ => rfl,
    show (2:DualNumber F).fst=(2:F) from rfl,show (2:DualNumber F).snd=0 from rfl,
    hr,hs,hc,ht,he] at h
  linear_combination -h

theorem second_sixth_coefficients (q : SecondActualPrime) (A B : PencilSource)
    (hA0 : A≠0) (hB0 : B≠0)
    (hA : secondV q A≤1) (hParam : secondV q trueParam≤secondV q A)
    (hB : 1≤secondV q B)
    (ha : secondV q secondOriginalEvenRow.a≤secondV q A)
    (hb : secondV q secondOriginalOddRow.b≤secondV q B)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤secondV q A)
    (hg : secondV q secondOriginalOddRow.g≤secondV q B) :
    let V := secondV q
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    ∃ O L K W P S H, V O≤V B ∧ V L≤V B ∧ V K≤V B ∧ V W≤V B ∧ V P≤1 ∧ V S≤1 ∧
      V H≤V B ∧ (V A<1 → V H<V B) ∧ V H≤V (z.x*secondFiniteActualH.snd) ∧
      2*z.c*u.r-z.t^2*u.g=z.c*H-O-z.t*L+z.s*K+z.s^2*W+u.r*(P-2*S*z.s) := by
  let V := secondV q
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let T := sectionT Y w
  let P := pOf Y T
  let S := vOf Y T
  let W := wOf Y T
  let e := P.coeff 11
  let H := S.coeff 6*e
  let K := P.coeff 7-e*T.coeff 8
  let L := S.coeff 5*P.coeff 8-P.coeff 5-W.coeff 2*P.coeff 7+
        e*(T.coeff 6-W.coeff 0*S.coeff 6-T.coeff 9*S.coeff 5)
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have hT : SectionOK Y w T := sectionT_ok hy _
  have hP9 : P.coeff 9=S.coeff 6*P.coeff 11 := by
    change (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11
    rw [hT.P9,hT.P11,mul_assoc]
  obtain ⟨_,_,h,_⟩ := SecondPole.three_low_slots hy hT.cent hT.L7 hT.P10 hP9 w.t w.c w.s w.r
  have h9 : (Y%ₘdFactor T W w.t w.c w.s w.r).coeff 9=0 :=
    second_actual_low_vanish 9 (Or.inl rfl)
  rw [h9,hT.L5] at h
  obtain ⟨hTg,hO,hS,hP,hW,_⟩ := second_undisplaced_grade q A B hA0 hB0 hA hParam hB ha hb hd hf hg
  let g := secondFiniteValGrade V (V A) (V B) hA
  have hH : g.pure 1 H := g.period (by decide) (g.mul (hS 6) (hP 11))
  have hK : g.pure 3 K := by
    have hK' : g.pure 7 (e*T.coeff 8) := g.period (by decide) (g.mul (hP 11) (hTg 8))
    unfold K
    rw [sub_eq_add_neg]
    exact g.period (by decide) (g.add (hP 7) (g.neg hK'))
  have hL : g.pure 1 L := by
    have ht₀ : g.pure 6 (W.coeff 0*S.coeff 6) := g.mul (hW 0) (hS 6)
    have ht₁ : g.pure 6 (T.coeff 9*S.coeff 5) := g.period (by decide) (g.mul (hTg 9) (hS 5))
    have ht₂ : g.pure 1 (e*(T.coeff 6-W.coeff 0*S.coeff 6-T.coeff 9*S.coeff 5)) := by
      simp only [sub_eq_add_neg]
      exact g.period (by decide) (g.mul (hP 11) (g.add (g.add (hTg 6) (g.neg ht₀)) (g.neg ht₁)))
    have hv : g.pure 5 (S.coeff 5*P.coeff 8) := g.period (by decide) (g.mul (hS 5) (hP 8))
    have hw : g.pure 5 (W.coeff 2*P.coeff 7) := g.period (by decide) (g.mul (hW 2) (hP 7))
    unfold L
    refine g.add ?_ ht₂
    simp only [sub_eq_add_neg]
    exact g.period (by decide) (g.add (g.add hv (g.neg (hP 5))) (g.neg hw))
  obtain ⟨_,_,_,_,_,_,ht₀,_,hc₀,hs₀,hr₀⟩ := second_original_colors
  have hh := sixth_scalar ((Y%ₘT).coeff 9) H (W.coeff 1) (S.coeff 6) K (P.coeff 8) L
    w.r w.s w.c w.t w.g e (T.coeff 9) hr₀ hs₀ hc₀ ht₀ (hP 11).1 h
  have hk : V K.snd≤V B := hK.2.trans (mul_le_of_le_one_left zero_le hA)
  have h6 : V (S.coeff 6).fst≤1 := (hS 6).2.trans hA
  have hstrict (h : V A<1) : V H.snd<V B := by
    have he0 : e.fst=0 := (hP 11).1
    change V ((S.coeff 6).fst*e.snd+(S.coeff 6).snd*e.fst)<V B
    rw [he0,mul_zero,add_zero,map_mul]
    exact (mul_le_of_le_one_left zero_le h6).trans_lt
      ((hP 11).2.trans_lt (mul_lt_of_lt_one_left (zero_lt_one.trans_le hB) h))
  have hscale : V H.snd≤V (secondOriginalEvenRow.x*secondFiniteActualH.snd) := by
    have hT' : 3*hOf Y T=secondFiniteActualH := (actual_second_H_constant hy w).2.2.2.2
    have he : e=w.x*hOf Y T := hT.P11
    have he' : w.x*secondFiniteActualH=3*e := by rw [he,←hT'];ring
    have hη := congrArg TrivSqZeroExt.snd he'
    change secondOriginalEvenRow.x*secondFiniteActualH.snd+w.x.snd*secondFiniteActualH.fst=
      3*e.snd+0*e.fst at hη
    rw [show w.x.snd=0 from secondFiniteActualX_snd_zero,zero_mul,zero_mul,add_zero,add_zero] at hη
    have he0 : e.fst=0 := (hP 11).1
    have h3 : V (3:PencilSource)=1 := secondAdic_nat_unit q 3 (by decide)
    change V ((S.coeff 6).fst*e.snd+(S.coeff 6).snd*e.fst)≤_
    rw [he0,mul_zero,add_zero,hη,map_mul,map_mul,h3,one_mul]
    exact mul_le_of_le_one_left zero_le h6
  exact ⟨((Y%ₘT).coeff 9).snd,L.snd,K.snd,(W.coeff 1).snd,(P.coeff 8).fst,(S.coeff 6).fst,H.snd,
    (hO 9).2,hL.2,hk,(hW 1).2,(hP 8).2,h6,hH.2,hstrict,hscale,hh⟩

#print axioms second_sixth_coefficients

theorem second_sixth_tight_at (q : SecondActualPrime) (A B : PencilSource)
    (hA0 : A≠0) (hB0 : B≠0)
    (hA : secondV q A≤1) (hParam : secondV q trueParam≤secondV q A)
    (hB : 1≤secondV q B)
    (ha : secondV q secondOriginalEvenRow.a≤secondV q A)
    (hb : secondV q secondOriginalOddRow.b≤secondV q B)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤secondV q A)
    (hg : secondV q secondOriginalOddRow.g≤secondV q B)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : secondV q secondOriginalEvenRow.t < secondV q secondOriginalEvenRow.c)
    (hhi : secondV q secondOriginalEvenRow.c < (secondV q secondOriginalEvenRow.t)^2)
    (hs : secondV q secondOriginalEvenRow.s < secondV q secondOriginalEvenRow.t) :
    let V := secondV q
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    let σ := z.c/z.t^2
    V (σ*u.r) ≤ V B ∧ V (2*σ*u.r-u.g) < V B := by
  let V := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  obtain ⟨O,L,K,W,P,S,H,hO,hL,hK,hW,hP,hS,hH,_,_,hh⟩ :=
    second_sixth_coefficients q A B hA0 hB0 hA hParam hB ha hb hd hf hg
  have h2 : V (2:PencilSource)=1 := secondAdic_nat_unit q 2 (by decide)
  exact SecondPole.sixth_tight V z.t z.c z.s u.r u.g O L K W P S H B
    h2 hB0 ht hc hhi hs hg hO hL hK hW hP hS hH hh

#print axioms second_sixth_tight_at

end
end MultiplicationBudget.BReflection.Semilinear
