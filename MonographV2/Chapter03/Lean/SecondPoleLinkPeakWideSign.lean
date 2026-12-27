import SecondPoleLinkPeakCount
import SecondPoleLinkMiddleRange
import SecondPoleLinkAcquire
import SecondActualHighSign

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 1000000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]

/-- Original coordinates only. The two rates are compared after cubing
to remove the choice of a cube root of the sixth coefficient. -/
structure SixthMiddle (v : Valuation K Γ) (a d f t c s : K) : Prop where
  high : peakSix (v a) (v d) (v f)
  steep : v f^4<v t^3
  sigma : v (f^2*(c/t^2)^3)<1
  pi : v (f^2*(t/c)^3)<1
  balance : v (c*s/(f*t^2))=1

namespace SixthMiddle
variable {v : Valuation K Γ} {a d f t c s : K} (h : SixthMiddle v a d f t c s)
include h

theorem pole : 1<v t := by
  by_contra! ht
  exact h.steep.not_ge ((pow_le_one₀ zero_le ht).trans (one_le_pow₀ h.high.1.le))

theorem rates_small :
    v (t/c)<1 ∧ v (c/t^2)<1 := by
  have p := (show 1≤v f^2 from one_le_pow₀ h.high.1.le)
  have small (r : K) (hr : v (f^2*r^3)<1) : v r<1 := by
    by_contra! e
    rw [map_mul,map_pow,map_pow] at hr
    exact hr.not_ge (one_le_mul_of_one_le_of_one_le p (one_le_pow₀ e))
  exact ⟨small _ h.pi,small _ h.sigma⟩

theorem band : v t<v c ∧ v c<v t^2 := by
  have p := zero_lt_one.trans h.pole
  have c0 : c≠0 := by
    intro e
    have q := h.balance
    rw [e,zero_mul,zero_div,map_zero] at q
    exact zero_ne_one q
  have pc := pos_of_ne_zero ((_root_.map_ne_zero v).mpr c0)
  have e := h.rates_small
  rw [map_div₀,map_div₀,map_pow,div_lt_one₀ pc,div_lt_one₀ (pow_pos p 2)] at e
  exact e

theorem normalized_s : v (c/t^2*s)=v f := by
  have e := h.balance
  have nf := (_root_.map_ne_zero v).mp (zero_lt_one.trans h.high.1).ne'
  have nt := (_root_.map_ne_zero v).mp (zero_lt_one.trans h.pole).ne'
  rw [show c*s/(f*t^2)=c/t^2*s/f by field_simp,map_div₀,
    div_eq_one_iff_eq (zero_lt_one.trans h.high.1).ne'] at e
  exact e

theorem dominant {μ : K} (m : μ=t/c ∨ μ=c/t^2) :
    v μ<1 ∧ v μ^3*v f^2<1 ∧ v μ*v d<1 ∧ v μ*v a^2<1 ∧ v (μ*f)^3<v f := by
  have u : v μ<1 := by rcases m with rfl|rfl;exact h.rates_small.1;exact h.rates_small.2
  have w : v (f^2*μ^3)<1 := by rcases m with rfl|rfl;exact h.pi;exact h.sigma
  rw [map_mul,map_pow,map_pow,mul_comm] at w
  have q (x : Γ) (hx : x^3≤v f^2) : v μ*x<1 := by
    by_contra! e
    have b : 1≤(v μ*x)^3 := one_le_pow₀ e
    rw [mul_pow] at b
    exact w.not_ge (b.trans (mul_le_mul_of_nonneg_left hx zero_le))
  refine ⟨u,w,q _ h.high.2.2,q _ ?_,?_⟩
  · rw [←pow_mul,show 2*3=3*2 by decide,pow_mul]
    exact pow_le_pow_left₀ zero_le h.high.2.1.le _
  rw [map_mul,mul_pow,pow_succ (v f) 2,←mul_assoc]
  exact mul_lt_of_lt_one_left (zero_lt_one.trans h.high.1) w

end SixthMiddle

#print axioms SixthMiddle
#print axioms SixthMiddle.pole
#print axioms SixthMiddle.rates_small
#print axioms SixthMiddle.band
#print axioms SixthMiddle.normalized_s
#print axioms SixthMiddle.dominant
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


def secondSixBand (q : SecondActualPrime) : Prop :=
  let z := secondOriginalEvenRow
  SixthMiddle (secondV q) z.a z.d z.f z.t z.c z.s

theorem second_rate_sign :
    let z := secondOriginalEvenRow
    let S := fractionSign P31
    S z.t=z.t ∧ S z.c=z.c ∧ S z.f= -z.f := by
  let S := fractionSign P31
  let T := AffineB.twelfth secondOriginalDualSource
  let W := wOf (AffineB.F secondOriginalDualSource) T
  have ht := good_twelfth (secondDualGrade S) actual_secondDual_aligned
  have t : S (T.coeff 4).fst=(T.coeff 4).fst := (ht 4).2
  have z : S (T.coeff 0).fst=(T.coeff 0).fst := (ht 0).2
  have w : S (W.coeff 0).fst=(W.coeff 0).fst := (actual_secondDivisions_graded.2.1 0).2
  refine ⟨t,?_,(actual_secondDivisions_graded.2.2.1 6).2⟩
  change S ((T.coeff 0).fst-(T.coeff 4).fst*(W.coeff 0).fst)=
    (T.coeff 0).fst-(T.coeff 4).fst*(W.coeff 0).fst
  rw [map_sub,map_mul,t,z,w]

theorem second_rate_invariant (μ : PencilSource)
    (hm : μ=secondOriginalEvenRow.t/secondOriginalEvenRow.c ∨
      μ=secondOriginalEvenRow.c/secondOriginalEvenRow.t^2) :
    fractionSign P31 μ=μ := by
  obtain ⟨a,b,_⟩ := second_rate_sign
  rcases hm with rfl|rfl
  · rw [map_div₀,a,b]
  rw [map_div₀,map_pow,a,b]

theorem second_shifted_a_control (q : SecondActualPrime) :
    let v := secondV q
    v actualSecondShiftedA≤max (v secondOriginalEvenRow.a) (v trueParam) ∧
    (v actualSecondShiftedA≤1 → v secondOriginalEvenRow.a≤1) := by
  let v := secondV q
  let m := algebraMap ℚ PencilSource (3/8)*secondOriginalTargetLabels 30
  have h : v m≤v trueParam := by
    have b : v (algebraMap ℚ PencilSource (3/8))≤1 := by
      rw [←map_algebra_rat (baseEmbedding familyTwo familyTwo_injective) (3/8)]
      exact secondAdic_base_le_one q _
    have z : v (secondOriginalTargetLabels 30)=v trueParam := by
      rw [show v (secondOriginalTargetLabels 30)=_ from secondAdic_target_exact q 30,
        show dst₂ (30:Fin 31)%2=1 by decide,pow_one]
    unfold m
    rw [map_mul,z]
    exact mul_le_of_le_one_left zero_le b
  refine ⟨v.map_sub_le (le_max_left _ _) (h.trans (le_max_right _ _)),?_⟩
  intro e
  have t := v.map_add_le e (h.trans (secondAdic_trueParam_small q).le)
  unfold actualSecondShiftedA at t
  unfold m at t
  rwa [sub_add_cancel] at t

theorem second_six_major (q : SecondActualPrime) (hq : secondGood q) (h : secondSixBand q)
    (μ A : PencilSource)
    (hm : μ=secondOriginalEvenRow.t/secondOriginalEvenRow.c ∨
      μ=secondOriginalEvenRow.c/secondOriginalEvenRow.t^2)
    (hA : secondV q A=max (secondV q actualSecondShiftedA) (secondV q (μ*secondOriginalEvenRow.f))) :
    let v := secondV q
    v A≠1 ∧ v A^3<v secondOriginalEvenRow.f ∧ v μ*v A^2<1 ∧
      v μ*v trueParam<v A ∧ v μ*v secondOriginalEvenRow.d<1 := by
  let v := secondV q
  let z := secondOriginalEvenRow
  change SixthMiddle v z.a z.d z.f z.t z.c z.s at h
  obtain ⟨_,e,k,_,f⟩ := h.dominant hm
  have hp : 0<v μ := by
    have t := (_root_.map_ne_zero v).mp (zero_lt_one.trans h.pole).ne'
    have c := (_root_.map_ne_zero v).mp (zero_lt_one.trans (h.pole.trans h.band.1)).ne'
    apply pos_of_ne_zero
    apply (_root_.map_ne_zero v).mpr
    rcases hm with rfl|rfl
    · exact div_ne_zero t c
    exact div_ne_zero c (pow_ne_zero _ t)
  have hx := second_shifted_a_control q
  have a : v actualSecondShiftedA^3<v z.f := by
    refine (pow_le_pow_left₀ zero_le hx.1 3).trans_lt ?_
    rcases max_choice (v z.a) (v trueParam) with i|i
    · rw [i]
      exact h.high.2.1
    rw [i]
    exact (pow_le_one₀ zero_le (secondAdic_trueParam_small q).le).trans_lt h.high.1
  have pair : v A=v actualSecondShiftedA ∨ v A=v (μ*z.f) := by rw [hA];exact max_choice _ _
  have lead : v A^3<v z.f := pair.elim (fun i=>by rw [i];exact a) (fun i=>by rw [i];exact f)
  refine ⟨?_,lead,?_,?_,k⟩
  · intro i
    rcases pair with p|p
    · have j := p.symm.trans i
      exact (actualSecondShiftedA_small q hq (hx.2 j.le)).ne j
    have j := p.symm.trans i
    have sign : fractionSign P31 (μ*z.f)= -(μ*z.f) := by
      rw [map_mul,second_rate_invariant μ hm,second_rate_sign.2.2,mul_neg]
    exact (second_integral_odd_small q hq _ sign j.le).ne j
  · by_contra! h'
    have g : 1≤(v μ*v A^2)^3 := one_le_pow₀ h'
    rw [mul_pow,←pow_mul,show 2*3=3*2 by decide,pow_mul] at g
    exact e.not_ge (g.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le lead.le _) zero_le))
  have m : v (μ*z.f)≤v A := (le_max_right _ _).trans hA.ge
  rw [map_mul] at m
  exact (mul_lt_mul_of_pos_left ((secondAdic_trueParam_small q).trans h.high.1) hp).trans_le m

#print axioms secondSixBand
#print axioms second_rate_sign
#print axioms second_rate_invariant
#print axioms second_shifted_a_control
#print axioms second_six_major

end
end MultiplicationBudget.BReflection.Semilinear
