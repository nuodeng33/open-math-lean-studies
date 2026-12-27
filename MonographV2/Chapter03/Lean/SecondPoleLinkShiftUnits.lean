import SecondPoleLinkShiftSlotRead

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 17000

variable {K Γ D : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  [CommRing D] [IsLocalRing D] (v : Valuation K Γ) (i : D →+* K)
  (hi : Function.Injective i) (hv : ∀ x, (∃ a, i a=x) ↔ v x≤1)

include hi in
theorem take_natural (n : ℕ) : takeResidue i (n:K)=n := by
  rw [←map_natCast i,take_from i hi,map_natCast]

include hi hv

theorem take_difference {x y : K} (hx : v x≤1) (hy : v y≤1) :
    takeResidue i (x-y)=takeResidue i x-takeResidue i y := by
  obtain ⟨a,rfl⟩ := (hv x).mpr hx
  obtain ⟨b,rfl⟩ := (hv y).mpr hy
  rw [←map_sub i,take_from i hi,take_from i hi,take_from i hi,map_sub]

theorem take_divisor {x b : K} (hx : v x≤1) (hb : v b=1) (hb' : takeResidue i b≠0) :
    takeResidue i (x/b)=takeResidue i x/takeResidue i b := by
  have hb0 := (_root_.map_ne_zero v).mp (show v b≠0 by rw [hb];exact one_ne_zero)
  have h : v (x/b)≤1 := by rwa [map_div₀,hb,div_one]
  rw [eq_div_iff hb',←take_mul v i hi hv _ _ h hb.le,div_mul_cancel₀ _ hb0]

theorem take_quadratic {x y z t a : K} (ht : v t≤1) (ha : v a≤1)
    (hy : v y≤1) (hz : v z≤1) (h : v (x+a*t^2-(y+t*z))<1) :
    let r := takeResidue i
    v x≤1 ∧ r x+r a*(r t)^2=r y+r t*r z := by
  have htz : v (t*z)≤1 := by rw [map_mul];exact (mul_le_of_le_one_left zero_le ht).trans hz
  have hs := v.map_add_le hy htz
  have ht₂ : v (t^2)≤1 := by rw [map_pow,pow_two];exact (mul_le_of_le_one_left zero_le ht).trans ht
  have hat : v (a*t^2)≤1 := by rw [map_mul];exact (mul_le_of_le_one_left zero_le ha).trans ht₂
  have hx := v.map_add_le h.le hs
  rw [sub_add_cancel] at hx
  have hx' := v.map_sub_le hx hat
  rw [add_sub_cancel_right] at hx'
  refine ⟨hx',?_⟩
  have eq := take_gap v i hi hv hs h
  rw [take_add v i hi hv _ _ hx' hat,take_add v i hi hv _ _ hy htz,
    take_mul v i hi hv _ _ ht hz,take_mul v i hi hv _ _ ha ht₂,
    pow_two,take_mul v i hi hv _ _ ht ht,←pow_two] at eq
  exact eq

theorem take_nonzero_norm {x : K} (hx : v x≤1) (h : takeResidue i x≠0) : v x=1 :=
  hx.eq_or_lt.resolve_right (fun he => h (take_small v i hi hv x he))

#print axioms take_natural
#print axioms take_difference
#print axioms take_divisor
#print axioms take_quadratic
#print axioms take_nonzero_norm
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


theorem second_take_29 (q : SecondActualPrime) :
    let i := primeToField (secondIdeal q)
    takeResidue i ratio29=shiftRatio (secondY q) ∧ shiftRatio (secondY q)≠0 := by
  let i := primeToField (secondIdeal q)
  let v := secondV q
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ a, i a=x) ↔ v x≤1 := second_scalar_local_iff q
  have hy : AlgebraicIndependent ℚ (secondY q) := (physicalLabels_degree (A:=C₂) (secondIdeal q)).1
  have h29 : secondOriginalTargetLabels 29=secondTrueY 29 := by
    rw [secondOriginalTargetLabels,scale,show dst₂ (29:Fin 31)%2=0 by decide,pow_zero,mul_one]
  have hs : takeResidue i 24=24 := take_natural i hi 24
  have ht : takeResidue i 24≠0 := by rw [hs];norm_num
  refine ⟨?_,div_ne_zero (hy.ne_zero 29) (by norm_num)⟩
  have div := take_divisor v i hi hv (x:=secondTrueY 29) (b:=24)
    (secondAdic_trueLabels_unit q 29).le (secondAdic_nat_unit q 24 (by decide)) ht
  rw [hs] at div
  rw [ratio29,h29]
  exact div.trans (congrArg (fun z : secondK q => z/24) (second_residue_ground q 29))

#print axioms second_take_29



theorem second_shift_finite_heads (q : SecondActualPrime) (hq : secondGood q)
    (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤1)
    (hs : max 1 (secondV q secondOriginalEvenRow.t)<secondV q secondOriginalEvenRow.s)
    (ht : secondV q secondOriginalEvenRow.t≤1) :
    let v := secondV q
    let z := secondOriginalEvenRow
    let y := secondShiftLabels q
    let r := takeResidue (primeToField (secondIdeal q))
    let t := r z.t
    let j := shiftJ/ratio29-5*z.f
    v (z.s*z.f)≤1 ∧ r (z.s*z.f)=dispF y t ∧
    v (z.s*j)≤1 ∧ r (z.s*j)=dispJ y t-5*dispF y t := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let y := secondShiftLabels q
  let i := primeToField (secondIdeal q)
  let r := takeResidue i
  let t := r z.t
  let j := shiftJ/ratio29-5*z.f
  let ρ := shiftRatio (secondY q)
  let F := secondShiftFormAt
  let A := (F 6).U.fst
  let B := (F 6).Xs.fst
  let U := (F 3).U.snd
  let W := (F 3).Xs.snd
  let a := U/ratio29-8*A
  let b := W/ratio29-8*B
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ a, i a=x) ↔ v x≤1 := second_scalar_local_iff q
  have h3 : v (3:PencilSource)=1 := secondAdic_nat_unit q 3 (by decide)
  have h8 : v (8:PencilSource)=1 := secondAdic_nat_unit q 8 (by decide)
  have h24 : v (-24:PencilSource)=1 := by
    rw [v.map_neg];exact secondAdic_nat_unit q 24 (by decide)
  have h3' : r 3=3 := take_natural i hi 3
  have h8' : r 8=8 := take_natural i hi 8
  have h24' : r (-24)= -24 := by
    have h : r 24=24 := take_natural i hi 24
    have h' := take_difference v i hi hv (show v 0≤1 by rw [map_zero];exact zero_le)
      (show v 24≤1 by rw [←v.map_neg];exact h24.le)
    change r (0-24)=r 0-r 24 at h'
    rw [zero_sub,show r 0=0 from take_zero i hi,h,zero_sub] at h'
    exact h'
  obtain ⟨hA,hB,hU,hW,hf',_⟩ := second_shift_read_heads q hq ha hd hf hs
  obtain ⟨ha',hb',hj⟩ := second_shift_J_estimate q hq ha hd hf hs
  change v (z.s*z.f+3*z.t^2-(A+z.t*B))<(max 1 (v z.t))^2 at hf'
  change v (z.s*j+(-24*z.t^2)-(a+z.t*b))<(max 1 (v z.t))^2 at hj
  rw [max_eq_left ht,one_pow] at hf' hj
  obtain ⟨htf,hrf⟩ := take_quadratic v i hi hv ht h3.le hA hB hf'
  obtain ⟨htj,hrj⟩ := take_quadratic v i hi hv ht h24.le ha' hb' hj
  change r (z.s*z.f)+r 3*t^2=r A+t*r B at hrf
  change r (z.s*j)+r (-24)*t^2=r a+t*r b at hrj
  have h := second_shift_low_slots q hq ha hd hf hs
  change (r A,r B,r U,r W)=
      (dispFConst y-y 16,dispF1 y,ρ*(dispJConst y-y 13+3*(dispFConst y-y 16)),
        ρ*(dispJ1 y+3*dispF1 y)) at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  obtain ⟨hp,hρ⟩ := second_take_29 q
  change r ratio29=ρ at hp
  change ρ≠0 at hρ
  have hp' : v ratio29=1 := ratio29_unit q
  have hs' (x y : PencilSource) (hx : v x≤1) (hy : v y≤1) :
      r (x/ratio29-8*y)=r x/ρ-8*r y := by
    have hx' : v (x/ratio29)≤1 := by rwa [map_div₀,hp',div_one]
    have hy' : v (8*y)≤1 := by rwa [map_mul,h8,one_mul]
    have hq' : r ratio29≠0 := hp.symm ▸ hρ
    exact (take_difference v i hi hv hx' hy').trans (by
      rw [take_divisor v i hi hv hx hp' hq',take_mul v i hi hv _ _ h8.le hy]
      change r x/r ratio29-r 8*r y=_
      rw [hp,h8'])
  rw [h3',h₁,h₂] at hrf
  rw [h24',hs' U A hU hA,hs' W B hW hB,h₁,h₂,h₃,h₄,
    mul_div_cancel_left₀ _ hρ,mul_div_cancel_left₀ _ hρ] at hrj
  refine ⟨htf,?_,htj,?_⟩
  · change r (z.s*z.f)=dispF y t
    unfold dispF
    linear_combination hrf
  change r (z.s*j)=dispJ y t-5*dispF y t
  unfold dispJ dispF
  linear_combination hrj

/-- Both scale units for a true quadratic pole. The conclusion covers
bounded and unbounded t without a nonzero assumption on t. -/
theorem second_shift_units (q : SecondActualPrime) (hq : secondGood q)
    (ho : Odd (secondInertia q))
    (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤1)
    (hs : max 1 (secondV q secondOriginalEvenRow.t)<secondV q secondOriginalEvenRow.s) :
    let v := secondV q
    let z := secondOriginalEvenRow
    let T := max 1 (v z.t)
    v z.s*v z.f=T^2 ∧ v (shiftJ/ratio29-5*z.f)=v z.f ∧ v shiftJ≤v z.f := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let T := max 1 (v z.t)
  have h : v z.s*v z.f=T^2 ∧ v (shiftJ/ratio29-5*z.f)=v z.f := by
    rcases le_or_gt (v z.t) 1 with ht|ht
    · obtain ⟨hy,hodd⟩ := second_shift_labels q hq ho ha hd hf hs
      obtain ⟨a,b,c,d⟩ := second_shift_finite_heads q hq ha hd hf hs ht
      let i := primeToField (secondIdeal q)
      have hi := primeToField_injective (secondIdeal q)
      have hv : ∀ x, (∃ a, i a=x) ↔ v x≤1 := second_scalar_local_iff q
      have m := take_nonzero_norm v i hi hv a (b.trans_ne (dispF_nonzero _ hy hodd _))
      have n := take_nonzero_norm v i hi hv c (d.trans_ne (dispJF_nonzero _ hy hodd _))
      change v (z.s*z.f)=1 at m
      change v (z.s*(shiftJ/ratio29-5*z.f))=1 at n
      rw [map_mul] at m n
      have hp := zero_lt_one.trans ((le_max_left _ _).trans_lt hs)
      exact ⟨by unfold T;rw [max_eq_left ht,one_pow,m],
        mul_left_cancel₀ hp.ne' (n.trans m.symm)⟩
    obtain ⟨_,_,_,_,_,_,_,he,_⟩ := second_shift_scales q hq ha hd hf hs
    exact ⟨by unfold T;rw [max_eq_right ht.le];exact he ht,second_shift_J_polar q hq ha hd hf hs ht⟩
  refine ⟨h.1,h.2,?_⟩
  have h5 : v (5*z.f)≤v z.f := by
    rw [map_mul,show v 5=1 from secondAdic_nat_unit q 5 (by decide),one_mul]
  have h' := v.map_add_le h.2.le h5
  rwa [sub_add_cancel,map_div₀,show v ratio29=1 from ratio29_unit q,div_one] at h'

#print axioms second_shift_finite_heads
#print axioms second_shift_units

end
end MultiplicationBudget.BReflection.Semilinear
