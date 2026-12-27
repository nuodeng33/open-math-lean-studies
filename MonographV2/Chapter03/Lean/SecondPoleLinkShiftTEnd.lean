import SecondPoleLinkShiftTCoeff
import SecondPoleLinkDualHeads

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 1950000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)


theorem disp_pole_tiny (t s f g x : K) (ht : 1<v t) (hsf : v s*v f=v t^2)
    (hxs : v (x*s)≤v f) (hg : v s^2*v g≤v t^3) :
    v x<v f^2 ∧ v g<v f^2 := by
  have hp := zero_lt_one.trans ht
  have hsp := pos_of_mul_pos_left ((pow_pos hp 2).trans_eq hsf.symm) zero_le
  have hfp := pos_of_mul_pos_right ((pow_pos hp 2).trans_eq hsf.symm) zero_le
  constructor
  · apply (mul_lt_mul_iff_left₀ hsp).mp
    rw [←map_mul,pow_two,mul_assoc,mul_comm (v f) (v s),hsf]
    exact hxs.trans_lt (lt_mul_of_one_lt_right hfp (one_lt_pow₀ ht (by decide)))
  apply (mul_lt_mul_iff_right₀ (pow_pos hsp 2)).mp
  refine hg.trans_lt ?_
  rw [←mul_pow,hsf,←pow_mul]
  exact pow_lt_pow_right₀ ht (by decide)

theorem disp_pole_bound_high (f x H J H₀ : K)
    (h6 : v 6=1) (hf : v f≤1) (hx : v x<v f^2) (hh : v H≤v f) (hj : v J≤v f)
    (h : H*x^2=6*H₀+6*x*J) : v H₀<v f ∧ v (x*H)<v f^2 := by
  have hx₁ : v x<1 := hx.trans_le (by rw [pow_two];exact (mul_le_of_le_one_left zero_le hf).trans hf)
  have hff : 0<v f*v f := by rw [←pow_two];exact zero_le.trans_lt hx
  have hfp := pos_of_mul_pos_right hff zero_le
  have hx₂ : v (H*x^2)<v f := by
    rw [map_mul,map_pow]
    exact (mul_le_mul_of_nonneg_right hh zero_le).trans_lt
      (mul_lt_of_lt_one_right hfp (pow_lt_one₀ zero_le hx₁ (by decide)))
  have hx₃ : v (6*x*J)<v f := by
    rw [map_mul,map_mul,h6,one_mul]
    exact (mul_le_mul_of_nonneg_left hj zero_le).trans_lt (mul_lt_of_lt_one_left hfp hx₁)
  have h' := v.map_sub_lt hx₂ hx₃
  rw [h,add_sub_cancel_right,map_mul,h6,one_mul] at h'
  refine ⟨h',?_⟩
  rw [map_mul]
  exact (mul_le_of_le_one_right zero_le (hh.trans hf)).trans_lt hx

theorem disp_pole_intercept (f x g u r B b₁ b₂ b₃ : K)
    (hf : v f≤1) (hx : v x<v f^2) (hg : v g<v f^2)
    (hu : v u≤1) (hr : v r≤1) (hb₁ : v b₁≤1) (hb₂ : v b₂≤1) (hb₃ : v b₃≤1)
    (h : B+x*b₁+x^2*b₂+x^3*b₃+g*u-x*r=0) : v B<v f^2 := by
  have hx₁ : v x≤1 := hx.le.trans (by rw [pow_two];exact (mul_le_of_le_one_left zero_le hf).trans hf)
  have hx₂ : v (x^2)<v f^2 := by
    rw [map_pow,pow_two];exact (mul_le_of_le_one_right zero_le hx₁).trans_lt hx
  have hx₃ : v (x^3)<v f^2 := by
    rw [pow_succ,map_mul];exact (mul_le_of_le_one_right zero_le hx₁).trans_lt hx₂
  have small {a b : K} (ha : v a<v f^2) (hb : v b≤1) : v (a*b)<v f^2 := by
    rw [map_mul];exact (mul_le_of_le_one_right zero_le hb).trans_lt ha
  rw [show B=x*r-(x*b₁+x^2*b₂+x^3*b₃+g*u) by linear_combination h]
  exact v.map_sub_lt (small hx hr) (v.map_add_lt
    (v.map_add_lt (v.map_add_lt (small hx hb₁) (small hx₂ hb₂)) (small hx₃ hb₃)) (small hg hu))

#print axioms disp_pole_tiny
#print axioms disp_pole_bound_high
#print axioms disp_pole_intercept
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insideShiftTUpper1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insideShiftTUpper2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insideShiftTUpper3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insideShiftTUpper4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insideShiftTUpper5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insideShiftTUpper6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insideShiftTUpper7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insideShiftTUpper8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insideShiftTUpper9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


theorem second_shift_t_tiny (q : SecondActualPrime) (hq : secondGood q)
    (ho : Odd (secondInertia q))
    (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤1)
    (hs : max 1 (secondV q secondOriginalEvenRow.t)<secondV q secondOriginalEvenRow.s)
    (ht : 1<secondV q secondOriginalEvenRow.t) :
    let v := secondV q
    let z := secondOriginalEvenRow
    let Y := secondOriginalDualTarget
    let T := sectionT Y secondOriginalDualRow
    v (secondPureIntercept.coeff 5).snd<v z.f^2 ∧
      v secondFiniteActualH0.snd<v z.f ∧ v ((pOf Y T).coeff 11).snd<v z.f^2 ∧
      v ((wOf Y T).coeff 1).snd<1 ∧ v (secondShiftFormAt 5).N.snd=1 ∧
      v secondShiftLeadJ<v z.f := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let Y := secondOriginalDualTarget
  let D := sectionT Y secondOriginalDualRow
  let P := pOf Y D
  let W := wOf Y D
  let Z := vOf Y D
  obtain ⟨_,hsf,hA,hp,_,hu,hxs,hB,hr,_,hg,_⟩ := second_shift_outer_frame q hq ho ha hd hf hs
  obtain ⟨_,_,_,hsg⟩ := second_shift_weighted_frame q hq ho ha hd hf hs
  change v z.s*v z.f=(max 1 (v z.t))^2 at hsf
  change v z.s^2*v u.g≤(max 1 (v z.t))^3 at hsg
  rw [max_eq_right ht.le] at hsf hsg
  obtain ⟨hx,hg'⟩ := disp_pole_tiny v z.t z.s z.f u.g z.x ht hsf hxs hsg
  have hsp := zero_lt_one.trans ((le_max_left _ _).trans_lt hs)
  have hfp := pos_of_mul_pos_right ((pow_pos (zero_lt_one.trans ht) 2).trans_eq hsf.symm) zero_le
  have hf0 := (_root_.map_ne_zero v).mp hfp.ne'
  have hf' := (actualSecondHigh_a_f_small q hq ha hf).2
  have hb1 : v u.b≤v 1 := hB.trans (map_one v).ge
  have hg1 : v u.g≤v 1 := hg.le.trans (map_one v).ge
  have hm : v z.f*v 1=v z.f := by rw [map_one,mul_one]
  have hH : v secondFiniteActualH.snd≤v z.f := by
    have h := (second_shift_high_project q z.f 1 hf0 one_ne_zero hf' hp (map_one v).ge
      hA hb1 hd le_rfl hg1 2).1
    change v (secondFiniteActualH.snd/(z.f*1))≤1 at h
    rw [mul_one,map_div₀] at h
    exact (div_le_one₀ hfp).mp h
  have hJ : v secondFiniteActualH1.snd≤v z.f :=
    (secondFinite_actual_high_bounds q z.f 1 hf hp (map_one v).ge hA hb1 hd le_rfl hg1).2.trans hm.le
  obtain ⟨hO,hXH⟩ := disp_pole_bound_high v z.f z.x secondFiniteActualH.snd secondFiniteActualH1.snd
    secondFiniteActualH0.snd (secondAdic_nat_unit q 6 (by decide)) hf hx hH hJ secondFiniteActual_high_zero
  obtain ⟨_,_,_,hβ,_⟩ := second_shift_scales q hq ha hd hf hs
  have hρ : v ratio29=1 := ratio29_unit q
  have hρ0 := (_root_.map_ne_zero v).mp (show v ratio29≠0 by rw [hρ];exact one_ne_zero)
  have hβ' : v secondFiniteShiftedB=1 := by
    have h := v.map_sub_eq_of_lt_right (show v (shiftb/ratio29+1)<v 1 by rw [map_one];exact hβ)
    rwa [add_sub_cancel_right,map_div₀,hρ,div_one,map_one,shiftb_physical] at h
  have hα : v actualSecondShiftedA≤v z.f := by
    unfold actualSecondShiftedA
    apply v.map_sub_le hA
    rw [map_mul,secondAdic_target_exact,show dst₂ (30:Fin 31)%2=1 by decide,pow_one]
    apply le_trans _ hp
    apply mul_le_of_le_one_left zero_le
    rw [←map_algebra_rat (baseEmbedding familyTwo familyTwo_injective) (3/8)]
    exact secondAdic_base_le_one q _
  have h8 : v (8:PencilSource)=1 := secondAdic_nat_unit q 8 (by decide)
  have h3 : v (3:PencilSource)=1 := secondAdic_nat_unit q 3 (by decide)
  have hv1 : 0<v 1 := by rw [map_one];exact zero_lt_one
  obtain ⟨_,_,_,d₀,d₁,d₂,_,hd₀,_,_,_,_,_,hd₁,hd₂,_,_,hb⟩ :=
    second_cubic_read q z.f 1 hf0 one_ne_zero hf hp (map_one v).ge hA hb1 hd le_rfl hg1
      0 z.f 1 (by rw [map_zero];exact zero_lt_one) hfp hv1 hf'
      (by rw [map_zero,zero_mul];exact zero_le) (by rw [map_zero,zero_mul];exact zero_le)
      hα (hβ'.le.trans (map_one v).ge)
  have hb₃ : v (-8*secondFiniteShiftedB)≤1 := by rw [map_mul,v.map_neg,h8,hβ',one_mul]
  have hB₀ := disp_pole_intercept v z.f z.x u.g z.u u.r d₀ d₁ d₂ (-8*secondFiniteShiftedB)
    hf hx hg' hu (hr.trans hf) (hd₁.trans (map_one v).le) (hd₂.trans (map_one v).le) hb₃ hb
  rw [hd₀] at hB₀
  obtain ⟨_,_,_,_,_,_,_,_,hW₁,hη,_⟩ := second_shift_46 q z.f 1 hf0 one_ne_zero
    hf hp (map_one v).ge hA hb1 hd le_rfl hg1
  have he : v (P.coeff 11).snd<v z.f^2 := by
    change z.x*secondFiniteActualH.snd=3*(P.coeff 11).snd at hη
    rwa [hη,map_mul,h3,one_mul] at hXH
  have hw : v (W.coeff 1).snd<1 := by
    change (W.coeff 1).snd=3*(shiftb+ratio29) at hW₁
    change v (shiftb/ratio29+1)<1 at hβ
    rw [show shiftb/ratio29+1=(shiftb+ratio29)/ratio29 by rw [add_div,div_self hρ0],
      map_div₀,hρ,div_one] at hβ
    rwa [hW₁,map_mul,h3,one_mul]
  have hn : v (secondShiftFormAt 5).N.snd=1 := by
    obtain ⟨_,_,hZ,_,hW,_⟩ := second_undisplaced_grade q z.f 1 hf0 one_ne_zero
      hf hp (map_one v).ge hA hb1 hd le_rfl hg1
    have hb₀ : (2*W.coeff 1-Z.coeff 5).snd=8*secondFiniteShiftedB :=
      (second_dual_heads (hW 2).1 (hW 1).1 (hZ 6).1 (hZ 5).1).2.1
    change v (Z.coeff 5-2*W.coeff 1).snd=1
    rw [←neg_sub,TrivSqZeroExt.snd_neg,v.map_neg,hb₀,map_mul,h8,hβ',one_mul]
  obtain ⟨_,_,hA₃,hX₃,_,hL⟩ := second_shift_read_heads q hq ha hd hf hs
  let F := secondShiftFormAt 3
  change v (z.s*secondShiftLeadJ-(F.U.snd+z.t*F.Xs.snd))<(max 1 (v z.t))^2 at hL
  rw [max_eq_right ht.le] at hL
  have hlead := (disp_bound v z.s secondShiftLeadJ 0 F.U.snd z.t F.Xs.snd (v z.t)
    ht.le le_rfl hA₃ hX₃ (by rwa [add_zero])).2 ht
  rw [add_zero,map_mul,←hsf] at hlead
  exact ⟨hB₀,hO,he,hw,hn,(mul_lt_mul_iff_right₀ hsp).mp hlead⟩

#print axioms second_shift_t_tiny

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 1950000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)


theorem disp_odd_small (f P H e a b c d C U B : K)
    (hf : v f≤1) (hH : v H<v f) (he : v e<v f^2)
    (ha : v a≤v f) (hb : v b≤1) (hc : v c≤1) (hd : v d≤1) (hB : v B<v f^2)
    (h1 : P-e*b=H) (h2 : C=a*(a*e)-P)
    (h3 : U+B=a*(P-e*c)+e*d) :
    v C<v f ∧ v U<v f^2 := by
  have hp := zero_le.trans_lt hH
  have hex : v e<v f := he.trans_le (by rw [pow_two];exact mul_le_of_le_one_right zero_le hf)
  have hP : v P<v f := by
    rw [show P=H+e*b by linear_combination h1]
    exact v.map_add_lt hH (by rw [map_mul];exact (mul_le_of_le_one_right zero_le hb).trans_lt hex)
  constructor
  · rw [h2]
    apply v.map_sub_lt _ hP
    rw [map_mul,map_mul]
    have ho := ha.trans hf
    exact (mul_le_of_le_one_left zero_le ho).trans_lt
      ((mul_le_of_le_one_left zero_le ho).trans_lt hex)
  rw [show U=a*(P-e*c)+e*d-B by linear_combination h3]
  apply v.map_sub_lt _ hB
  apply v.map_add_lt
  · rw [map_mul,pow_two]
    apply (mul_le_mul_of_nonneg_right ha zero_le).trans_lt
    apply mul_lt_mul_of_pos_left _ hp
    apply v.map_sub_lt hP
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le hc).trans_lt hex
  rw [map_mul]
  exact (mul_le_of_le_one_right zero_le hd).trans_lt he

open Polynomial MultiplicationBudget.OrderedB MultiplicationBudget.BRowBridge MultiplicationBudget.StagesB
open TrivSqZeroExt

theorem disp_odd_project {Y T : (DualNumber K)[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (hl : (lOf Y T).coeff 7=0) (h10 : (pOf Y T).coeff 10=0)
    (h9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11)
    {F : Γ} (hF : F≤1)
    (hV : (secondFiniteValGrade v F (v 1) hF).Good (vOf Y T))
    (hP : (secondFiniteValGrade v F (v 1) hF).Good (pOf Y T))
    (hW : (secondFiniteValGrade v F (v 1) hF).Good (wOf Y T))
    (hL : (secondFiniteValGrade v F (v 1) hF).Good (lOf Y T)) :
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    let e := (P.coeff 11).snd
    let B := (shiftR0 (Y/ₘT) V).coeff 5
    let G := shiftForm T V W P L (Y%ₘT)
    let n := (G 5).N.snd
    let k := (L.coeff 3-P.coeff 11).snd
    let a := (V.coeff 6).fst
    let b := (W.coeff 1).snd
    let f := (L.coeff 6).fst
    let g := (L.coeff 5).snd
    (G 7).D.snd= -k+(n+b)*f+(a-(W.coeff 2).fst)*g ∧
    (G 5).Xs.snd= -2*k+2*(n+2*b)*f ∧
    (G 7).Cc.snd=a*(a*e)-(P.coeff 7).snd ∧
    (G 7).U.snd+B.snd=a*((P.coeff 7).snd-e*(T.coeff 8).fst)+e*((T.coeff 6).fst-(V.coeff 2).fst) ∧
    (G 7).Xs.snd= -2*g := by
  let V := vOf Y T
  let W := wOf Y T
  let P := pOf Y T
  let L := lOf Y T
  obtain ⟨hn,hx,hd,hc,hu,_⟩ := disp_special_coeff hy ht hl h10 h9
  have h7 := (shift_seven_coeff (T:=T) (P:=P) (L:=L) (O:=Y%ₘT) (v_top hy ht)
    (w_top hy ht)).2.1
  have he : (P.coeff 11).fst=0 := (hP 11).1
  have hv : (V.coeff 5).fst=0 := (hV 5).1
  have hw : (W.coeff 1).fst=0 := (hW 1).1
  have hf : (L.coeff 6).snd=0 := (hL 6).1
  have hg : (L.coeff 5).fst=0 := (hL 5).1
  have ha : (V.coeff 6).snd=0 := (hV 6).1
  have hh := congrArg TrivSqZeroExt.snd hu
  unfold P at he
  unfold V at hv ha
  unfold W at hw
  unfold L at hf hg
  unfold P L at h7
  dsimp only at hh ⊢
  rw [hn,hx,hd,hc,h7]
  simp only [snd_add] at hh
  rw [hh]
  simp only [fst_add,fst_sub,fst_mul,fst_neg,snd_add,snd_sub,snd_neg,
    show ∀ a b : DualNumber K, (a*b).snd=a.fst*b.snd+a.snd*b.fst from fun _ _ => rfl,
    show (2:DualNumber K).fst=(2:K) from rfl,show (2:DualNumber K).snd=0 from rfl,
    he,hv,hw,hf,hg,ha,zero_mul,mul_zero,zero_add,add_zero,sub_zero]
  exact ⟨by trivial,by ring,by trivial,by trivial,by trivial⟩

#print axioms disp_odd_small
#print axioms disp_odd_project
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insideShiftTEnd1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insideShiftTEnd2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insideShiftTEnd3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insideShiftTEnd4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insideShiftTEnd5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insideShiftTEnd6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insideShiftTEnd7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insideShiftTEnd8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insideShiftTEnd9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


/-- The middle slopes of the two odd cuts have the same coefficient
after removing the actual high intercept. -/
theorem second_shift_t_readout (q : SecondActualPrime) (hq : secondGood q)
    (ho : Odd (secondInertia q))
    (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤1)
    (hs : max 1 (secondV q secondOriginalEvenRow.t)<secondV q secondOriginalEvenRow.s)
    (ht : 1<secondV q secondOriginalEvenRow.t) :
    let v := secondV q
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    let F := secondShiftFormAt
    let n := (F 5).N.snd
    v n=1 ∧ v ((F 7).D.snd-n*z.f)<v z.f ∧ v ((F 5).Xs.snd-2*n*z.f)<v z.f ∧
      v (F 7).Cc.snd<v z.f ∧ v (F 7).U.snd<v z.f^2 ∧ (F 7).Xs.snd= -2*u.g := by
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
  let F := secondShiftFormAt
  let n := (F 5).N.snd
  let k := secondShiftLeadJ
  let e := (P.coeff 11).snd
  let b := (W.coeff 1).snd
  let D := (V.coeff 6).fst-(W.coeff 2).fst
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have hT : SectionOK Y w T := sectionT_ok hy w
  have h9 : P.coeff 9=V.coeff 6*P.coeff 11 := by
    change (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11
    rw [hT.P9,hT.P11,mul_assoc]
  obtain ⟨_,hsf,hA,hp,_,_,_,hB,_,_,hg,_⟩ := second_shift_outer_frame q hq ho ha hd hf hs
  obtain ⟨_,_,_,hsg⟩ := second_shift_weighted_frame q hq ho ha hd hf hs
  change v z.s*v z.f=(max 1 (v z.t))^2 at hsf
  change v z.s^2*v u.g≤(max 1 (v z.t))^3 at hsg
  rw [max_eq_right ht.le] at hsf hsg
  have hfp := pos_of_mul_pos_right ((pow_pos (zero_lt_one.trans ht) 2).trans_eq hsf.symm) zero_le
  have hf0 := (_root_.map_ne_zero v).mp hfp.ne'
  obtain ⟨htg,_,hV,hP,hW,hL⟩ := second_undisplaced_grade q z.f 1 hf0 one_ne_zero hf hp
    (map_one v).ge hA (hB.trans (map_one v).ge) hd le_rfl (hg.le.trans (map_one v).ge)
  obtain ⟨hBp,hO,he,hb,hn,hk⟩ := second_shift_t_tiny q hq ho ha hd hf hs ht
  have h7 : (P.coeff 7).snd-e*(V.coeff 4).fst=secondFiniteActualH0.snd := by
    have h : P.coeff 7-P.coeff 11*V.coeff 4=secondFiniteActualH0 :=
      (second_dual_heads (hW 2).1 (hW 1).1 (hV 6).1 (hV 5).1).2.2.2.2.2.2.1
    have h' := congrArg TrivSqZeroExt.snd h
    change (P.coeff 7).snd-((P.coeff 11).fst*(V.coeff 4).snd+e*(V.coeff 4).fst)=_ at h'
    rwa [show (P.coeff 11).fst=0 from (hP 11).1,zero_mul,zero_add] at h'
  obtain ⟨hd',hx,hc,hu,hg'⟩ := disp_odd_project v hy hT.cent hT.L7 hT.P10 h9 hf hV hP hW hL
  have hv6 : v (V.coeff 6).fst≤v z.f := (hV 6).2
  have hd'₀ : v D≤1 := v.map_sub_le (hv6.trans hf) (le_trans (hW 2).2 hf)
  obtain ⟨hC,hU⟩ := disp_odd_small v z.f (P.coeff 7).snd secondFiniteActualH0.snd e
    (V.coeff 6).fst (V.coeff 4).fst (T.coeff 8).fst ((T.coeff 6).fst-(V.coeff 2).fst)
    (F 7).Cc.snd (F 7).U.snd (secondPureIntercept.coeff 5).snd hf hO he hv6 (hV 4).2 (htg 8).2
    (v.map_sub_le (le_trans (htg 6).2 hf) (le_trans (hV 2).2 hf)) hBp h7 hc hu
  have he₁ : (L.coeff 6).fst=z.f := congrArg TrivSqZeroExt.fst hT.L6
  have he₂ : (L.coeff 5).snd=u.g := congrArg TrivSqZeroExt.snd hT.L5
  change (F 7).D.snd= -k+(n+b)*(L.coeff 6).fst+D*(L.coeff 5).snd at hd'
  change (F 5).Xs.snd= -2*k+2*(n+2*b)*(L.coeff 6).fst at hx
  change (F 7).Xs.snd= -2*(L.coeff 5).snd at hg'
  rw [he₁,he₂] at hd'
  rw [he₁] at hx
  rw [he₂] at hg'
  obtain ⟨hD,hX⟩ := disp_pole_middle v z.t z.s z.f u.g n D b k (secondAdic_nat_unit q 2 (by decide))
    ht hsf hf hb hsg hd'₀ hk
  rw [←hd'] at hD
  rw [←hx] at hX
  exact ⟨hn,hD,hX,hC,hU,hg'⟩

#print axioms second_shift_t_readout



/-- A true quadratic displacement cannot coexist with a quartic pole
over an odd residue extension of a good prime. -/
theorem second_shift_t_integral (q : SecondActualPrime) (hq : secondGood q)
    (ho : Odd (secondInertia q))
    (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤1)
    (hs : max 1 (secondV q secondOriginalEvenRow.t)<secondV q secondOriginalEvenRow.s) :
    secondV q secondOriginalEvenRow.t≤1 := by
  by_contra! ht
  let v := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let T := sectionT Y w
  let L := lOf Y T
  let F := secondShiftFormAt
  let n := (F 5).N.snd
  have h2 : v (2:PencilSource)=1 := secondAdic_nat_unit q 2 (by decide)
  have h3 : v (3:PencilSource)=1 := secondAdic_nat_unit q 3 (by decide)
  have h7 : v (7:PencilSource)=1 := secondAdic_nat_unit q 7 (by decide)
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have hT : SectionOK Y w T := sectionT_ok hy w
  obtain ⟨_,hsf,hA,hp,_,_,_,hB,hr,_,hg,_⟩ := second_shift_outer_frame q hq ho ha hd hf hs
  obtain ⟨hc,hsr,_,_⟩ := second_shift_weighted_frame q hq ho ha hd hf hs
  change v z.s*v z.f=(max 1 (v z.t))^2 at hsf
  change v z.c≤(max 1 (v z.t))^2 at hc
  change v z.s*v u.r≤max 1 (v z.t)*v z.f at hsr
  rw [max_eq_right ht.le] at hsf hc hsr
  have hfp := pos_of_mul_pos_right ((pow_pos (zero_lt_one.trans ht) 2).trans_eq hsf.symm) zero_le
  have hf0 := (_root_.map_ne_zero v).mp hfp.ne'
  have hv1 : v z.f*v 1≤v z.f := by rw [map_one,mul_one]
  have hform := second_shift_form q z.f 1 hf0 one_ne_zero hf hp (map_one v).ge hA
    (hB.trans (map_one v).ge) hd le_rfl (hg.le.trans (map_one v).ge)
  let g := secondFiniteValGrade v (v z.f) (v 1) hf
  have h₅ : (F 5).good g 5 ∧ (F 5).row w.t w.c w.s w.r w.g w.r=0 := by
    have h : L.coeff 5=w.g := hT.L5
    rw [←h]
    exact hform 5 (by decide)
  have h₇ : (F 7).good g 7 ∧ (F 7).row w.t w.c w.s w.r 0 0=0 := by
    have h : (F 7).row w.t w.c w.s w.r (L.coeff 7) 0=0 := (hform 7 (by decide)).2
    refine ⟨(hform 7 (by decide)).1,?_⟩
    rwa [show L.coeff 7=0 from hT.L7] at h
  have hn₇ : (F 7).N=0 := (shift_seven_coeff (T:=T) (P:=pOf Y T) (L:=L)
    (O:=Y%ₘT) (v_top hy hT.cent) (w_top hy hT.cent)).1
  obtain ⟨a0,a1,a2,_,ac,as₀,ar₀,_,ar₁,az⟩ := h₅.1
  obtain ⟨b0,b1,_,_,_,_,br₀,_,br₁,bz⟩ := h₇.1
  obtain ⟨_,_,_,_,_,_,hT',_,hC,hS,hR⟩ := second_original_colors
  have hread₅ := shift_odd_read (F 5) w.t w.c w.s w.r w.g hT' hC hS hR h₅.2
  have hread₇ := shift_seven_read (F 7) w.t w.c w.s w.r hT' hC hS hR hn₇ h₇.2
  obtain ⟨hn,hD,hX,hcc,hU,hL⟩ := second_shift_t_readout q hq ho ha hd hf hs ht
  obtain ⟨hu,hx,_,_,he,_⟩ := second_shift_read_heads q hq ha hd hf hs
  change v (z.s*z.f+3*z.t^2-((F 6).U.fst+z.t*(F 6).Xs.fst))<(max 1 (v z.t))^2 at he
  rw [max_eq_right ht.le] at he
  have e6 := (disp_bound v z.s z.f (3*z.t^2) (F 6).U.fst z.t (F 6).Xs.fst
    (v z.t) ht.le le_rfl hu hx he).2 ht
  have e5 := disp_pole_five v z.t z.c z.s u.r z.f u.g n
    (F 5).O.snd (F 5).L.snd (F 5).D.snd (F 5).Cc.snd (F 5).U.snd (F 5).V.fst
    (F 5).Xs.snd (F 5).Xr.fst (F 5).Z.fst h2 h3 ht hsf hc hsr hf (hr.trans hf) hg
    (le_trans a0.2 (map_one v).le) (le_trans a1.2 (map_one v).le)
    (le_trans a2.2 (map_one v).le) (le_trans ac.2 (map_one v).le)
    (le_trans as₀.2 hv1) ar₀.2 hX ar₁.2 (le_trans az.2 hf) hread₅
  dsimp only at hread₇
  change (F 7).Xs.snd= -2*u.g at hL
  rw [hL] at hread₇
  have e7 := disp_pole_seven v z.t z.c z.s u.r z.f u.g n
    (F 7).O.snd (F 7).L.snd (F 7).D.snd (F 7).Cc.snd (F 7).U.snd (F 7).V.fst
    (F 7).Xr.fst (F 7).Z.fst ht hsf hc hsr (hr.trans hf)
    (le_trans b0.2 hv1) (le_trans b1.2 hv1) hD hcc hU br₀.2 br₁.2 bz.2 hread₇
  exact disp_pole_end v z.t z.s z.f u.g n h2 h3 h7 ht hn hsf e5 e6 e7

#print axioms second_shift_t_integral

end
end MultiplicationBudget.BReflection.Semilinear
