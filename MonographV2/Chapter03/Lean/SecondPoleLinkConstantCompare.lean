import SecondPoleLinkConstantOne
import SecondPoleLinkConstantInfinity
import SecondPoleLinkColumnB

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


theorem second_constant_lead (q : SecondActualPrime) (hq : secondGood q)
    (A B : PencilSource) (F : SecondTopFrame q A B)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hab : secondV q (actualSecondShiftedA*secondFiniteShiftedB)<secondV q A*secondV q B)
    (hz : secondV q trueParam<secondV q A*secondV q B)
    (hj : secondV q secondFiniteActualH1.snd<secondV q A*secondV q B) :
    (secondV q B=1 → secondV q actualSecondShiftedA<secondV q A) ∧
      (secondV q A=secondV q trueParam → secondV q secondFiniteShiftedB<secondV q B) := by
  let v := secondV q
  let y := secondTrueY
  let a := actualSecondShiftedA
  let b := secondFiniteShiftedB
  let z := trueParam
  let U := a*Q y true
  let W := b*z*Q y false
  let J := secondFiniteActualH1.snd
  let M := v A*v B
  have hv : ∀ x, (∃ r, primeToField (secondIdeal q) r=x) ↔ v x≤1 := second_scalar_local_iff q
  obtain ⟨m,n,hm,hn⟩ := second_slope_integral q hq (F.a.trans F.small.le) hd
  have hm' : v secondMain≤1 := (hv _).mp ⟨m,hm⟩
  have hn' : v secondRest≤1 := (hv _).mp ⟨n,hn⟩
  have hab' : v a*v b<M := by rw [←map_mul];exact hab
  have hs : v (J+U+W)<M := near_slope_small v a b z (y 29) (y 30) J secondMain secondRest
    (Q y false) (Q y true) (v A) (v B) (secondAdic_nat_unit q 4 (by decide))
    (secondAdic_nat_unit q 512 (by decide)) (secondAdic_nat_unit q 1280 (by decide))
    (secondAdic_nat_unit q 140 (by decide)) F.small F.big F.alpha F.beta F.param
    (secondAdic_trueLabels_unit q 29) (secondAdic_trueLabels_unit q 30) hm' hn' hab' hz second_slope_split
  have hU : v U=v a := by rw [show U=a*Q y true from rfl,map_mul,(second_intermediate_units q).2.2,mul_one]
  have hW : v W=v b*v z := by rw [show W=b*z*Q y false from rfl,map_mul,map_mul,
    (second_intermediate_units q).2.1,mul_one]
  rw [add_assoc] at hs
  have hu := v.map_sub_lt hs hj
  rw [add_sub_cancel_left] at hu
  constructor
  · intro hB
    have hw : v W<M := by
      rw [hW];exact (mul_le_of_le_one_left zero_le (F.beta.trans hB.le)).trans_lt hz
    have h := v.map_sub_lt hu hw
    change v (U+W-W)<v A*v B at h
    rwa [add_sub_cancel_right,hU,hB,mul_one] at h
  intro hA
  have ha : v U<M := hU.trans_lt (F.alpha.trans_lt (hA.trans_lt hz))
  have h := v.map_sub_lt hu ha
  change v (U+W-U)<v A*v B at h
  change v A=v z at hA
  rw [add_sub_cancel_left,hW,←hA,mul_comm (v b)] at h
  exact (mul_lt_mul_iff_right₀ F.pos).mp h

theorem second_constant_pure_alternative (q : SecondActualPrime) (hq : secondGood q)
    (A B : PencilSource) (C : SecondConstantScale q A B)
    (hH : secondV q secondFiniteActualH.snd<secondV q A*secondV q B)
    (hj : secondV q secondFiniteActualH1.snd<secondV q A*secondV q B) :
    let v := secondV q
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    let a := actualSecondShiftedA
    let b := secondFiniteShiftedB
    (v A=v trueParam ∧ v B=1) ∨
      (v trueParam<v A ∧ v B=1 ∧ v a<v A ∧ v z.f=v A ∧ v u.g<v B) ∨
      (v A=v trueParam ∧ 1<v B ∧ v b<v B ∧ v u.g=v B ∧ v z.f<v A) ∨
      (v trueParam<v A ∧ 1<v B ∧
        ((v a<v A ∧ v z.f=v A ∧ v u.g<v B ∧ v b=v B) ∨
         (v b<v B ∧ v u.g=v B ∧ v z.f<v A ∧ v a=v A))) := by
  let F := C.bounds
  let D := C.lower
  let v := secondV q
  let a := actualSecondShiftedA
  let b := secondFiniteShiftedB
  have ha0 := (_root_.map_ne_zero v).mp F.pos.ne'
  have hb0 := (_root_.map_ne_zero v).mp (zero_lt_one.trans_le F.big).ne'
  have hab (hz : v trueParam<v A*v B) : v (a*b)<v A*v B := by
    by_contra! h
    rw [map_mul] at h
    have he := second_shifted_top_norm q (hz.trans_le h)
    exact hH.not_ge (h.trans_eq he.symm)
  have aux := second_one_intercept q A B ha0 hb0 F.small F.param F.big F.a F.b D.hd
    F.f F.g D.hk
  rcases F.param.eq_or_lt with hA|hA
  · rcases F.big.eq_or_lt with hB|hB
    · exact Or.inl ⟨hA.symm,hB.symm⟩
    have hz := hA.trans_lt (lt_mul_of_one_lt_right F.pos hB)
    have hb := (second_constant_lead q hq A B F D.hd (hab hz) hz hj).2 hA.symm
    have hg := F.g.eq_or_lt.resolve_right (fun h => hb.ne (C.beta hB h))
    have hf := F.f.lt_or_eq.resolve_right
      (fun h => aux true false (C.keepA hA.symm) hB (Or.inr ⟨rfl,rfl,hb⟩) h hg)
    exact Or.inr (Or.inr (Or.inl ⟨hA.symm,hB,hb,hg,hf⟩))
  have hz := hA.trans_le (le_mul_of_one_le_right zero_le F.big)
  rcases F.big.eq_or_lt with hB|hB
  · have ha := (second_constant_lead q hq A B F D.hd (hab hz) hz hj).1 hB.symm
    have hf := F.f.eq_or_lt.resolve_right (fun h => ha.ne (C.alpha hA h))
    have hg := F.g.lt_or_eq.resolve_right
      (fun h => aux false true hA (C.keepB hB.symm) (Or.inl ⟨rfl,rfl,ha⟩) hf h)
    exact Or.inr (Or.inl ⟨hA,hB.symm,ha,hf,hg⟩)
  refine Or.inr (Or.inr (Or.inr ⟨hA,hB,?_⟩))
  have h := hab hz
  rw [map_mul] at h
  rcases near_opposite v a b _ _ F.alpha F.beta h with ha|hb
  · have hf := F.f.eq_or_lt.resolve_right (fun e => ha.ne (C.alpha hA e))
    have hg := F.g.lt_or_eq.resolve_right (fun e => ha.ne ((C.lost hA hB).1 hf e).1)
    exact Or.inl ⟨ha,hf,hg,C.beta hB hg⟩
  have hg := F.g.eq_or_lt.resolve_right (fun e => hb.ne (C.beta hB e))
  have hf := F.f.lt_or_eq.resolve_right (fun e => hb.ne ((C.lost hA hB).1 e hg).2)
  exact Or.inr ⟨hb,hg,hf,C.alpha hA hf⟩

#print axioms second_constant_lead
#print axioms second_constant_pure_alternative




theorem second_constant_infinity_lead (q : SecondActualPrime) (A B : PencilSource)
    (C : SecondConstantScale q A B)
    (hx : 1<secondV q secondOriginalEvenRow.x) :
    let v := secondV q
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    let a := actualSecondShiftedA
    let b := secondFiniteShiftedB
    (v a<v A → v z.f=v A → v b<v B) ∧ (v b<v B → v u.g=v B → v a<v A) := by
  let v := secondV q
  let F := C.bounds
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let k := z.u/z.x^3
  let a := actualSecondShiftedA
  let b := secondFiniteShiftedB
  have h8 : v 8=1 := secondAdic_nat_unit q 8 (by decide)
  have reduce (a b f g A B : PencilSource) (hp : 0<v A) (hp' : 0<v B)
      (hg : v g≤v B) (h₁ : v (-8*a+f*k)<v A) (h₂ : v (-8*b+g*k)<v B)
      (ha : v a<v A) (hf : v f=v A) : v b<v B := by
    have h₃ : v (-8*a)<v A := by rw [map_mul,v.map_neg,h8,one_mul];exact ha
    have h := v.map_sub_lt h₁ h₃
    rw [add_sub_cancel_left,map_mul,hf] at h
    have hk := (mul_lt_mul_iff_right₀ hp).mp (h.trans_eq (mul_one _).symm)
    have h₄ : v (g*k)<v B := by
      rw [map_mul]
      exact (mul_le_mul_of_nonneg_right hg zero_le).trans_lt (mul_lt_of_lt_one_right hp' hk)
    have h' := v.map_sub_lt h₂ h₄
    rwa [add_sub_cancel_right,map_mul,v.map_neg,h8,one_mul] at h'
  obtain ⟨h6,h5,_⟩ := second_far_infinity q A B F C.lower.hd hx
  have hp := zero_lt_one.trans_le F.big
  exact ⟨reduce a b z.f u.g A B F.pos hp F.g h6 h5,reduce b a u.g z.f B A hp F.pos F.f h5 h6⟩

theorem second_constant_no_opposite (q : SecondActualPrime) (hq : secondGood q)
    (ho : Odd (secondInertia q)) (A B : PencilSource) (C : SecondConstantScale q A B) :
    let v := secondV q
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    (v A=v trueParam → v z.f<v A → v actualSecondShiftedA=v A) ∧
      (v B=1 → v u.g<v B → v secondFiniteShiftedB=v B) := by
  let v := secondV q
  let F := C.bounds
  let D := C.lower
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  have h₂ : v (2*z.t)≤1 := by
    rw [map_mul,show v 2=1 from secondAdic_nat_unit q 2 (by decide),one_mul]
    exact D.ht
  obtain ⟨_,_,h6,h5⟩ := second_constant_pure q A B F D
  have hn := Nat.not_even_iff_odd.mpr ho
  constructor
  · intro hA hf
    refine F.alpha.eq_or_lt.resolve_right ?_
    intro ha
    have h := v.map_sub_lt h6 (show v (2*z.t*z.f)<v A by
      rw [map_mul];exact (mul_le_of_le_one_left zero_le h₂).trans_lt hf)
    rw [add_sub_cancel_right] at h
    exact hn (second_column_a_even q D.hd (h.trans_eq hA) (ha.trans_eq hA) (hf.trans_eq hA))
  intro hB hg
  refine F.beta.eq_or_lt.resolve_right ?_
  intro hb
  have h := v.map_sub_lt h5 (show v (2*z.t*u.g)<v B by
    rw [map_mul];exact (mul_le_of_le_one_left zero_le h₂).trans_lt hg)
  rw [add_sub_cancel_right] at h
  exact hn (second_column_b_even q hq (F.a.trans F.small.le) D.hd (F.f.trans F.small.le)
    (h.trans_eq hB) (hb.trans_eq hB) (hg.trans_eq hB))

theorem second_constant_bounded (q : SecondActualPrime) (hq : secondGood q)
    (ho : Odd (secondInertia q)) (A B : PencilSource) (C : SecondConstantScale q A B) :
    secondV q secondOriginalEvenRow.x≤1 ∧ secondV q secondOriginalEvenRow.u≤1 := by
  have hx : secondV q secondOriginalEvenRow.x≤1 := by
    by_contra! hx
    obtain ⟨hH,hj⟩ := C.x hx
    obtain ⟨ha,hb⟩ := second_constant_infinity_lead q A B C hx
    obtain ⟨hα,hβ⟩ := second_constant_no_opposite q hq ho A B C
    rcases second_constant_pure_alternative q hq A B C hH hj with
      ⟨hA,hB⟩|⟨_,hB,h,hf,hg⟩|⟨hA,_,h,hg,hf⟩|⟨_,_,h⟩
    · exact second_constant_x_retained q A B C hA hB hx
    · exact (ha h hf).ne (hβ hB hg)
    · exact (hb h hg).ne (hα hA hf)
    rcases h with ⟨h,hf,_,h'⟩|⟨h,hg,_,h'⟩
    · exact (ha h hf).ne h'
    exact (hb h hg).ne h'
  exact ⟨hx,le_of_not_gt (fun hu => second_constant_not_flat q hq A B C (C.u hx hu))⟩

#print axioms second_constant_infinity_lead
#print axioms second_constant_no_opposite
#print axioms second_constant_bounded




theorem second_constant_seven_quant (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondTopFrame q A B) (D : SecondConstantBounds q A B) :
    let v := secondV q
    v secondFiniteActualH0.snd≤v secondOriginalEvenRow.c⁻¹*(v A*v B) := by
  let z := secondOriginalEvenRow
  let v := secondV q
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let T := sectionT Y w
  let V := vOf Y T
  let P := pOf Y T
  let L := lOf Y T
  let e := P.coeff 11
  let M := v A*v B
  have hY : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have hT : SectionOK Y w T := sectionT_ok hY _
  have hA0 := (_root_.map_ne_zero v).mp F.pos.ne'
  have hB0 := (_root_.map_ne_zero v).mp (zero_lt_one.trans_le F.big).ne'
  obtain ⟨_,_,hV,hP,hW,_⟩ := second_undisplaced_grade q A B hA0 hB0 F.small.le
    F.param F.big F.a F.b D.hd F.f F.g
  obtain ⟨_,_,_,_,hξ,_,hK,_⟩ := second_dual_heads (hW 2).1 (hW 1).1 (hV 6).1 (hV 5).1
  change z.x*secondFiniteActualH.snd=3*e.snd at hξ
  change P.coeff 7-e*V.coeff 4=secondFiniteActualH0 at hK
  have he := D.eta
  rw [hξ,map_mul,show v 3=1 from secondAdic_nat_unit q 3 (by decide),one_mul] at he
  have h := second_constant_quant q A B F D 7 (by decide)
  change v ((cut V P 7).snd+2*z.t*(L.coeff 7).snd)≤v z.c⁻¹*M at h
  rw [cut,show V.coeff 7=0 from (v_top hY hT.cent).prev (by decide),mul_zero,sub_zero,
    show L.coeff 7=0 from hT.L7,TrivSqZeroExt.snd_zero,mul_zero,add_zero] at h
  rw [←hK,TrivSqZeroExt.snd_sub]
  refine v.map_sub_le h ?_
  change v (e.fst*(V.coeff 4).snd+e.snd*(V.coeff 4).fst)≤v z.c⁻¹*M
  rw [show e.fst=0 from (hP 11).1,zero_mul,zero_add,map_mul]
  exact (mul_le_of_le_one_right zero_le (hV 4).2).trans he

theorem second_constant_x_larger (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondTopFrame q A B) (D : SecondConstantBounds q A B)
    (hx : secondV q secondOriginalEvenRow.c⁻¹<secondV q secondOriginalEvenRow.x) :
    secondV q secondFiniteActualH.snd<secondV q A*secondV q B ∧
      secondV q secondFiniteActualH1.snd<secondV q A*secondV q B := by
  let z := secondOriginalEvenRow
  let v := secondV q
  let H := secondFiniteActualH.snd
  let J := secondFiniteActualH1.snd
  let K := secondFiniteActualH0.snd
  let M := v A*v B
  have hm : 0<M := mul_pos F.pos (zero_lt_one.trans_le F.big)
  have hp := zero_le.trans_lt hx
  have hs := mul_lt_mul_of_pos_right hx hm
  have hH : v H<M := by
    have h := D.eta.trans_lt hs
    rw [map_mul] at h
    exact (mul_lt_mul_iff_right₀ hp).mp h
  have h₁ : v (z.x*(z.x*H))<v z.x*M := by
    rw [map_mul];exact mul_lt_mul_of_pos_left F.eta hp
  have h6 : v 6=1 := secondAdic_nat_unit q 6 (by decide)
  have h₂ : v (6*K)<v z.x*M := by
    rw [map_mul,h6,one_mul]
    exact (second_constant_seven_quant q A B F D).trans_lt hs
  have h := v.map_sub_lt h₁ h₂
  have he : H*z.x^2=6*K+6*z.x*J := secondFiniteActual_high_zero
  rw [show z.x*(z.x*H)-6*K=6*(z.x*J) by linear_combination he,map_mul,h6,one_mul,map_mul] at h
  exact ⟨hH,(mul_lt_mul_iff_right₀ hp).mp h⟩

#print axioms second_constant_seven_quant
#print axioms second_constant_x_larger




theorem second_constant_u_larger (q : SecondActualPrime) (A B : PencilSource)
    (C : SecondConstantScale q A B) (p : PencilSource) (hp : secondV q p≤1)
    (hx : secondV q secondOriginalEvenRow.x≤secondV q p)
    (hδ : secondV q secondOriginalEvenRow.c⁻¹≤secondV q p)
    (hu : secondV q p<secondV q (secondOriginalEvenRow.u-2*secondOriginalEvenRow.t)) :
    SecondFlatRows q A B := by
  let v := secondV q
  let F := C.bounds
  let D := C.lower
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let M := v A*v B
  let R := secondPureIntercept
  let t := z.t
  let a := actualSecondShiftedA
  let b := secondFiniteShiftedB
  let η := z.x*secondFiniteActualH.snd
  let J := secondFiniteActualH1.snd
  have hb := zero_lt_one.trans_le F.big
  have hm := mul_pos F.pos hb
  obtain ⟨_,_,l₆,l₅⟩ := second_constant_pure_quant q A B F D
  have l₃ := second_constant_mix_quant q A B F D
  obtain ⟨h₆,h₅,h₃⟩ := second_top_high q A B F D.hd p hp hx
  have aux (P f X : PencilSource)
      (hl : v (P+2*t*f)≤v z.c⁻¹*v X) (hh : v (P+z.u*f)≤v p*v X)
      (hX : 0<v X) : v f<v X := by
    have h := v.map_sub_le hh (hl.trans (mul_le_mul_of_nonneg_right hδ zero_le))
    rw [show P+z.u*f-(P+2*t*f)=(z.u-2*t)*f by ring,map_mul] at h
    exact (mul_lt_mul_iff_right₀ (zero_le.trans_lt hu)).mp
      (h.trans_lt (mul_lt_mul_of_pos_right hu hX))
  have hf := aux (R.coeff 6).fst z.f A l₆ h₆ F.pos
  have hg := aux (R.coeff 5).snd u.g B l₅ h₅ hb
  have hD : v deepEntry<M := by
    have h := v.map_sub_le h₃ (l₃.trans (mul_le_mul_of_nonneg_right hδ zero_le))
    change v (3*squareMixedIntercept.snd+z.u*deepEntry-
      (3*squareMixedIntercept.snd+2*t*deepEntry))≤v p*M at h
    rw [show 3*squareMixedIntercept.snd+z.u*deepEntry-(3*squareMixedIntercept.snd+2*t*deepEntry)=
      (z.u-2*t)*deepEntry by ring,map_mul] at h
    exact (mul_lt_mul_iff_right₀ (zero_le.trans_lt hu)).mp
      (h.trans_lt (mul_lt_mul_of_pos_right hu hm))
  have hW : v (72*(a*u.g+b*z.f))<M := by
    rw [map_mul,show v 72=1 from secondAdic_nat_unit q 72 (by decide),one_mul]
    apply v.map_add_lt
    · rw [map_mul]
      exact (mul_le_mul_of_nonneg_right F.alpha zero_le).trans_lt (mul_lt_mul_of_pos_left hg F.pos)
    rw [map_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_left F.beta zero_le).trans_lt (mul_lt_mul_of_pos_right hf hb)
  have hη : v (12*η)<M := by
    rw [map_mul,show v 12=1 from secondAdic_nat_unit q 12 (by decide),one_mul]
    exact F.eta
  have h := v.map_sub_lt (v.map_add_lt hD hη) hW
  change v (24*J+72*(a*u.g+b*z.f)-12*η+12*η-72*(a*u.g+b*z.f))<M at h
  rw [sub_add_cancel,add_sub_cancel_right,map_mul,
    show v 24=1 from secondAdic_nat_unit q 24 (by decide),one_mul] at h
  exact ⟨hf,hg,D.hk,h⟩

theorem second_constant_difference_bound (q : SecondActualPrime) (hq : secondGood q)
    (ho : Odd (secondInertia q)) (A B : PencilSource) (C : SecondConstantScale q A B) :
    let v := secondV q
    let z := secondOriginalEvenRow
    v (z.u-2*z.t)≤max (v z.x) (v z.c⁻¹) := by
  let v := secondV q
  let z := secondOriginalEvenRow
  have hx := (second_constant_bounded q hq ho A B C).1
  have hc : v z.c⁻¹≤1 := by rw [map_inv₀];exact (inv_lt_one_of_one_lt₀ C.lower.hc).le
  change v (z.u-2*z.t)≤max (v z.x) (v z.c⁻¹)
  apply le_of_not_gt
  intro h
  apply second_constant_not_flat q hq A B C
  rcases le_total (v z.x) (v z.c⁻¹) with h'|h'
  · exact second_constant_u_larger q A B C z.c⁻¹ hc h' le_rfl ((le_max_right _ _).trans_lt h)
  exact second_constant_u_larger q A B C z.x hx le_rfl h' ((le_max_left _ _).trans_lt h)

#print axioms second_constant_u_larger
#print axioms second_constant_difference_bound

end
end MultiplicationBudget.BReflection.Semilinear
