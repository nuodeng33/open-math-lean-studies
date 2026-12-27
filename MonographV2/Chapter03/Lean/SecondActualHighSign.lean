import SecondActualPrimeLocal
import SecondActualDualGrade
import SixthActualNumeratorSource

/-! At the actual retained places, a negative eigenvector which is
integral must reduce to zero. The argument stays in the original
pencil and uses the actual residue action on the normalization. -/
namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
open MultiplicationBudget.BRowBridge IsDedekindDomain
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000

local instance : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance : Module.IsTorsionFree PencilBase PencilSource := .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance : IsDedekindDomain C₂ := IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance : IsFractionRing C₂ PencilSource := integralClosure.isFractionRing_of_finite_extension PencilField PencilSource

private theorem odd_cross {C F : Type} [CommRing C] [Field F]
    (i : C →+* F) (hi : Function.Injective i)
    (g : C ≃+* C) (σ : F ≃+* F) (hg : ∀ a, i (g a) = σ (i a))
    (n b : C) (x : F) (h : x * i b = i n) (hs : σ x = -x) :
    g n * b + n * g b = 0 := by
  apply hi
  rw [map_add,map_mul,map_mul,hg,hg,←h,map_mul,hs,map_zero]
  ring

private theorem cross_mem {R : Type} [CommRing R] (p : Ideal R) (g : R ≃+* R)
    (hres : ∀ a, g a-a ∈ p) (n b : R) (hcross : g n*b+n*g b=0) :
    (2:R)*n*b ∈ p := by
  have he : (2:R)*n*b = -((g n-n)*b+n*(g b-b)) := by linear_combination hcross
  rw [he,Ideal.neg_mem_iff]
  exact p.add_mem (p.mul_mem_right b (hres n)) (p.mul_mem_left n (hres b))

theorem second_integral_odd_small (q : SecondActualPrime)
    (hq : actualGood familyTwo familyTwo_special (family₂_sign_fixed _) q)
    (x : PencilSource) (hs : fractionSign P31 x= -x)
    (hx : (actualSecondHeightOne q).valuation PencilSource x ≤ 1) :
    (actualSecondHeightOne q).valuation PencilSource x < 1 := by
  let α:=polynomialSign (L 31)
  let σ:=fractionSign P31
  let hc : CommutesBase α σ := actual_base_commutes familyTwo familyTwo_injective (family₂_sign_fixed _)
  let g:=restrictInvolution α σ hc (fractionSign_involutive P31)
  let hg:=restrict_commutes α σ hc (fractionSign_involutive P31)
  let p:=zeroPrime (L 31)
  let hp:=polynomialSign_baseResidueFixed (L 31)
  let : q.val.IsPrime := q.property.1
  let : q.val.LiesOver p := q.property.2
  change ∃ hfix:primeAction α g hg p hp q=q,fixedResidueAuto α g hg p hp q hfix=1 at hq
  obtain ⟨hfix,H⟩:=hq
  have hres (a : C₂) : g a-a ∈ q.val := by
    have he := DFunLike.congr_fun H (Ideal.Quotient.mk q.val a)
    change Ideal.Quotient.mk q.val (g a)=Ideal.Quotient.mk q.val a at he
    exact Ideal.Quotient.eq.mp he
  let v := actualSecondHeightOne q
  let ι := algebraMap C₂ PencilSource
  have hgι (a : C₂) : ι (g a)=σ (ι a) := rfl
  obtain ⟨n,d,hn⟩ := v.exists_primeCompl_mul_eq_of_integer x hx
  let b : C₂ := d.val
  change x*ι b=ι n at hn
  have hb : b ∉ q.val := d.property
  have hcross : g n*b+n*g b=0 :=
    odd_cross ι (IsFractionRing.injective C₂ PencilSource) g σ hgι n b x hn hs
  have hmem : (2:C₂)*n*b ∈ q.val := cross_mem q.val g hres n b hcross
  have h₂ : (2:C₂) ∉ q.val := by
    have he : v.valuation PencilSource (ι 2)=1 := by
      rw [map_ofNat]
      exact secondAdic_nat_unit q 2 (by decide)
    exact v.valuation_eq_one_iff_notMem.mp he
  have hn' : n ∈ q.val :=
    (q.property.1.mem_or_mem ((q.property.1.mem_or_mem hmem).resolve_right hb)).resolve_left h₂
  have hsmall : v.valuation PencilSource (ι n) < 1 := (v.valuation_lt_one_iff_mem _).mpr hn'
  have hunit : v.valuation PencilSource (ι b)=1 := v.valuation_eq_one_iff_notMem.mpr hb
  rw [←hn,map_mul,hunit,mul_one] at hsmall
  exact hsmall

def actualSecondShiftedA : PencilSource :=
  secondOriginalEvenRow.a-algebraMap ℚ PencilSource (3/8)*secondOriginalTargetLabels (30:Fin 31)

theorem actualSecond_a_small (q : SecondActualPrime)
    (hq : actualGood familyTwo familyTwo_special (family₂_sign_fixed _) q)
    (ha : (actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.a ≤ 1) :
    (actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.a < 1 := by
  apply second_integral_odd_small q hq _ _ ha
  exact (good_twelfth (secondDualGrade (fractionSign P31)) actual_secondDual_aligned 10).2

theorem actualSecondHigh_a_f_small (q : SecondActualPrime)
    (hq : actualGood familyTwo familyTwo_special (family₂_sign_fixed _) q)
    (ha : (actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.a ≤ 1)
    (hf : (actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.f ≤ 1) :
    (actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.a < 1 ∧
    (actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.f < 1 :=
  ⟨actualSecond_a_small q hq ha,second_integral_odd_small q hq _
    ((actual_secondDivisions_graded.2.2.1 6).2) hf⟩

theorem actualSecond_s_small (q : SecondActualPrime)
    (hq : actualGood familyTwo familyTwo_special (family₂_sign_fixed _) q)
    (hs : (actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.s ≤ 1) :
    (actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.s < 1 := by
  let Y:=AffineB.F secondOriginalDualSource
  let D:=AffineB.twelfth secondOriginalDualSource
  let p:=((pOf Y D).coeff 10).fst
  have hp : fractionSign P31 p = -p := (actual_secondDivisions_graded.2.2.2 10).2
  apply second_integral_odd_small q hq _ _ hs
  change fractionSign P31 (algebraMap ℚ PencilSource (1/2) * -p) =
    -(algebraMap ℚ PencilSource (1/2) * -p)
  have hrat := map_algebra_rat (fractionSign P31).toRingHom (1/2)
  change fractionSign P31 (algebraMap ℚ PencilSource (1/2)) = algebraMap ℚ PencilSource (1/2) at hrat
  rw [map_mul,hrat,map_neg,hp,neg_neg,mul_neg,neg_neg]

theorem actualSecondShiftedA_small (q : SecondActualPrime)
    (hq : actualGood familyTwo familyTwo_special (family₂_sign_fixed _) q)
    (ha : (actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.a ≤ 1) :
    (actualSecondHeightOne q).valuation PencilSource actualSecondShiftedA < 1 := by
  let V := (actualSecondHeightOne q).valuation PencilSource
  apply V.map_sub_lt (actualSecond_a_small q hq ha)
  have hr : V (algebraMap ℚ PencilSource (3/8)) ≤ 1 := by
    rw [←map_algebra_rat (baseEmbedding familyTwo familyTwo_injective) (3/8)]
    exact secondAdic_base_le_one q _
  rw [map_mul,show V (secondOriginalTargetLabels 30) = V trueParam by
    change (actualSecondHeightOne q).valuation PencilSource (secondOriginalTargetLabels 30)=_
    rw [secondAdic_target_exact,show dst₂ (30:Fin 31)%2=1 by decide,pow_one]]
  exact (mul_le_of_le_one_left zero_le hr).trans_lt (secondAdic_trueParam_small q)

#print axioms second_integral_odd_small
#print axioms actualSecondHigh_a_f_small
#print axioms actualSecond_s_small
#print axioms actualSecondShiftedA_small
end
end MultiplicationBudget.BReflection.Semilinear
