import SecondPoleLinkFarSystem
import SecondPoleLinkResidue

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

open MultiplicationBudget.PencilTwist.Terminal SecondPole

theorem second_far_forced (q : SecondActualPrime) (A B : PencilSource) (F : SecondFarFrame q A B)
    (hδ : secondV q (secondOriginalEvenRow.t^2/secondOriginalEvenRow.c)≤1) :
    let v := secondV q
    (v actualSecondShiftedA<v A → v A=v trueParam) ∧
      (v secondFiniteShiftedB<v B → v B=1) := by
  let v := secondV q
  let z := secondOriginalEvenRow
  have h2 : v (2:PencilSource)=1 := secondAdic_nat_unit q 2 (by decide)
  have h8 : v (8:PencilSource)=1 := secondAdic_nat_unit q 8 (by decide)
  have hrat : v (algebraMap ℚ PencilSource (3/8))≤1 := by
    rw [←map_algebra_rat (baseEmbedding familyTwo familyTwo_injective) (3/8)]
    exact secondAdic_base_le_one q _
  constructor
  · intro h
    have hc : v (8*(z.t^2/z.c)*actualSecondShiftedA)<v A := by
      rw [map_mul,map_mul,h8,one_mul]
      exact (mul_le_of_le_one_left zero_le hδ).trans_lt h
    have hf := v.map_sub_lt F.eighth hc
    rw [add_sub_cancel_left,map_mul,h2,one_mul] at hf
    by_contra he
    have hz := F.param.lt_of_ne (Ne.symm he)
    have h30 : v (secondOriginalTargetLabels 30)=v trueParam := by
      rw [secondAdic_target_exact,show dst₂ (30:Fin 31)%2=1 by decide,pow_one]
    have ht : v (algebraMap ℚ PencilSource (3/8)*secondOriginalTargetLabels 30)<v A := by
      rw [map_mul,h30]
      exact (mul_le_of_le_one_left zero_le hrat).trans_lt hz
    have ha := v.map_add_lt h ht
    unfold actualSecondShiftedA at ha
    rw [sub_add_cancel] at ha
    exact (max_lt (max_lt ha hf) hz).ne F.left.symm
  intro h
  have hc : v (8*(z.t^2/z.c)*secondFiniteShiftedB)<v B := by
    rw [map_mul,map_mul,h8,one_mul]
    exact (mul_le_of_le_one_left zero_le hδ).trans_lt h
  have hg := v.map_sub_lt F.ninth hc
  rw [add_sub_cancel_left,map_mul,h2,one_mul] at hg
  by_contra he
  have hz := F.big.lt_of_ne (Ne.symm he)
  have h29 : v (secondOriginalTargetLabels 29)=1 := by
    rw [secondAdic_target_exact,show dst₂ (29:Fin 31)%2=0 by decide,pow_zero]
  have ht : v (algebraMap ℚ PencilSource (3/8)*secondOriginalTargetLabels 29)<v B := by
    rw [map_mul,h29,mul_one]
    exact hrat.trans_lt hz
  have hb := v.map_add_lt h ht
  unfold secondFiniteShiftedB at hb
  rw [sub_add_cancel] at hb
  exact (max_lt (max_lt hb hg) hz).ne F.right.symm

theorem second_far_slope (q : SecondActualPrime) (hq : secondGood q)
    (A B : PencilSource) (F : SecondFarFrame q A B)
    (hδ : secondV q (secondOriginalEvenRow.t^2/secondOriginalEvenRow.c)≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hab : secondV q (actualSecondShiftedA*secondFiniteShiftedB)<secondV q A*secondV q B)
    (hz : secondV q trueParam<secondV q A*secondV q B) :
    secondV q secondFiniteActualH1.snd=secondV q A*secondV q B := by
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
  obtain ⟨ha,hb⟩ := second_far_forced q A B F hδ
  have hU : v U=v a := by rw [show U=a*Q y true from rfl,map_mul,(second_intermediate_units q).2.2,mul_one]
  have hW : v W=v b*v z := by rw [show W=b*z*Q y false from rfl,map_mul,map_mul,
    (second_intermediate_units q).2.1,mul_one]
  have hZ : v (U+W)=M := by
    rcases near_opposite v a b _ _ F.alpha F.beta hab' with h|h
    · have hx : v z=v A := (ha h).symm
      have hy : v b=v B := F.beta.eq_or_lt.resolve_right (fun k =>
        hz.ne (by rw [hb k,mul_one];exact hx))
      have h' : v U<M := hU.trans_lt (h.trans_le (le_mul_of_one_le_right zero_le F.big))
      have h'' : v W=M := by rw [hW,hx,hy,mul_comm]
      rw [add_comm,v.map_add_eq_of_lt_left (h'.trans_eq h''.symm),h'']
    have hx : v B=1 := hb h
    have hy : v a=v A := F.alpha.eq_or_lt.resolve_right (fun k =>
      hz.ne (by rw [ha k,hx,mul_one]))
    have h' : v W<M := by
      rw [hW,mul_comm]
      exact (mul_le_of_le_one_right zero_le (h.trans_eq hx).le).trans_lt hz
    have h'' : v U=M := by unfold M;rw [hU,hx,hy,mul_one]
    rw [v.map_add_eq_of_lt_left (h'.trans_eq h''.symm),h'']
  rw [add_assoc] at hs
  have h' : v (-(U+W))=M := by rw [v.map_neg,hZ]
  have h'' := v.map_add_eq_of_lt_left (hs.trans_eq h'.symm)
  rw [show -(U+W)+(J+(U+W))=J by ring,h'] at h''
  exact h''


theorem second_far_nonzero (q : SecondActualPrime) (hq : secondGood q)
    (A B : PencilSource) (F : SecondFarFrame q A B)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : (secondV q secondOriginalEvenRow.t)^2≤secondV q secondOriginalEvenRow.c)
    (hH : secondV q secondFiniteActualH.snd<secondV q A*secondV q B) :
    secondV q (actualSecondShiftedA*secondFiniteShiftedB)=secondV q A*secondV q B := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let δ := z.t^2/z.c
  let M := v A*v B
  have hδ : v δ≤1 := by
    rw [show δ=z.t^2/z.c from rfl,map_div₀,map_pow]
    exact (div_le_one₀ ((pow_pos (zero_lt_one.trans ht) 2).trans_le hc)).mpr hc
  refine (show v (actualSecondShiftedA*secondFiniteShiftedB)≤M by
    rw [map_mul];exact mul_le_mul F.alpha F.beta zero_le zero_le).eq_or_lt.resolve_right ?_
  intro hab
  have hz : v trueParam<M := by
    have hh : v (120*actualSecondShiftedA*secondFiniteShiftedB)<M := by
      rw [mul_assoc,map_mul,show v 120=1 from secondAdic_nat_unit q 120 (by decide),one_mul]
      exact hab
    have h := v.map_sub_lt hH hh
    rw [second_normal_top,add_sub_cancel_left,map_mul,(second_intermediate_units q).1,mul_one] at h
    exact h
  have hJ := second_far_slope q hq A B F hδ hd hab hz
  have h₁ : v (δ*secondFiniteActualH.snd)<M := by
    rw [map_mul];exact (mul_le_of_le_one_left zero_le hδ).trans_lt hH
  have h := v.map_sub_lt h₁ (second_far_rows q A B F hd ht hc).1
  rw [sub_sub_cancel,map_mul,show v 6=1 from secondAdic_nat_unit q 6 (by decide),one_mul] at h
  exact h.ne hJ

#print axioms second_far_forced
#print axioms second_far_slope
#print axioms second_far_nonzero


end
end MultiplicationBudget.BReflection.Semilinear

