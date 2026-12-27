import SecondPoleLinkPhysical
import SecondPoleLinkAcquire

/-! The normalized mixed slope equals minus the two physical linear
columns. Neither coefficient is chosen to be one. -/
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


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole


theorem second_slope_integral (q : SecondActualPrime) (hq : secondGood q)
    (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1) :
    let i := primeToField (secondIdeal q)
    ∃ M N : secondDVR q, i M=secondMain ∧ i N=secondRest := by
  let i := primeToField (secondIdeal q)
  have hv : ∀ x, (∃ a, i a=x) ↔ secondV q x≤1 := second_scalar_local_iff q
  have hy (j : Fin 31) : ∃ a, i a=secondTrueY j :=
    (hv _).mpr (secondAdic_trueLabels_unit q j).le
  choose y hy using hy
  obtain ⟨a,ha'⟩ := (hv _).mpr (actualSecondShiftedA_small q hq ha).le
  obtain ⟨d,hd'⟩ := (hv _).mpr hd
  obtain ⟨n,hn⟩ := (hv _).mpr (second_intermediate_units q).1.le
  obtain ⟨z,hz⟩ := (hv _).mpr (secondAdic_trueParam_small q).le
  refine ⟨slopeMain a d (y 30) (y 28) z,
    4*slopeRest a d (y 30) (y 29) (y 28) n (y 26) (y 25) (y 23) z-7*y 29*(y 30)^3*z^2,?_,?_⟩
  · change i (slopeMain a d (y 30) (y 28) z)=secondMain
    simp only [secondMain,slopeMain,map_add,map_mul,map_ofNat,map_sub,map_pow,ha',hd',hy,hz]
  change i (4*slopeRest a d (y 30) (y 29) (y 28) n (y 26) (y 25) (y 23) z-7*y 29*(y 30)^3*z^2)=secondRest
  simp only [secondRest,slopeRest,map_add,map_mul,map_ofNat,map_sub,map_pow,ha',hd',hy,hz,hn]

theorem second_slope_residue (q : SecondActualPrime) (hq : secondGood q)
    (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1) (d : SecondMiddle q) (he : d.Normalized q) :
    let ρ := IsLocalRing.residue (secondDVR q)
    ρ d.J= -(ρ (d.y 0)*ρ (d.w 3)+ρ (d.w 0)*ρ (d.y 3)) := by
  let i := primeToField (secondIdeal q)
  let ρ := IsLocalRing.residue (secondDVR q)
  let V := secondV q
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ a, i a=x) ↔ V x≤1 := second_scalar_local_iff q
  obtain ⟨M,N,hM,hN⟩ := second_slope_integral q hq ha hd
  obtain ⟨_,hs,hA,hB,_,_,hw,hy,hJ,hAB,hμz,hμB,_⟩ := he
  have hp := pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hA)
  have hr := pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hB)
  obtain ⟨a,ha'⟩ := (hv _).mpr (actualSecondShiftedA_small q hq ha).le
  obtain ⟨z,hz⟩ := (hv _).mpr (secondAdic_trueParam_small q).le
  obtain ⟨m,hm⟩ := (hv _).mpr hs.le
  obtain ⟨w,hw'⟩ := (hv (secondTrueY 29)).mpr (secondAdic_trueLabels_unit q 29).le
  obtain ⟨y,hy'⟩ := (hv (secondTrueY 30)).mpr (secondAdic_trueLabels_unit q 30).le
  obtain ⟨k,hk⟩ := (hv (trueParam/(d.A*d.B))).mpr (by
    rw [map_div₀,map_mul]
    exact (div_le_one₀ (mul_pos hp hr)).mpr hAB)
  obtain ⟨u,hu⟩ := (hv (d.μ/d.B)).mpr (by rw [map_div₀];exact (div_le_one₀ hr).mpr hμB)
  obtain ⟨v,hv'⟩ := (hv (d.μ*trueParam/d.A)).mpr (by
    rw [map_div₀,map_mul]
    exact (div_le_one₀ hp).mpr hμz)
  have hra : ρ a=0 := strict_zero V i hi hv a (by rw [ha'];exact actualSecondShiftedA_small q hq ha)
  have hrz : ρ z=0 := strict_zero V i hi hv z (by rw [hz];exact secondAdic_trueParam_small q)
  have hrm : ρ m=0 := strict_zero V i hi hv m (by rw [hm];exact hs)
  have haa : i (d.w 0)=actualSecondShiftedA/d.A := hw 0
  have hbb : i (d.y 0)=secondFiniteShiftedB/d.B := hy 0
  have hq₁ : i (d.w 3)=d.μ*trueParam*Q secondTrueY false/d.A := hw 3
  have hq₂ : i (d.y 3)=d.μ*Q secondTrueY true/d.B := hy 3
  have hred : 512*(d.J+d.w 0*d.y 3+d.y 0*d.w 3) =
      4*m*d.w 0*d.y 0*M + m*k*N + 1280*u*d.w 0*a^2*w-140*v*d.y 0*z^2*y^3 := by
    apply hi
    change i (512*(d.J+d.w 0*d.y 3+d.y 0*d.w 3)) =
      i (4*m*d.w 0*d.y 0*M + m*k*N + 1280*u*d.w 0*a^2*w-140*v*d.y 0*z^2*y^3)
    simp only [map_mul,map_sub,map_add,map_pow,map_ofNat,haa,hbb,hq₁,hq₂,
      ha',hw',hy',hm,hk,hu,hv',hz]
    rw [show i d.J=d.μ*secondFiniteActualH1.snd/(d.A*d.B) from hJ,
      show i M=secondMain from hM,show i N=secondRest from hN]
    apply mul_left_cancel₀ (mul_ne_zero hA hB)
    have hform := second_slope_split
    dsimp only at hform
    linear_combination (norm := (field_simp;ring)) d.μ*hform
  have h := congrArg ρ hred
  simp only [map_mul,map_sub,map_add,map_pow,map_ofNat,hra,hrz,hrm] at h
  change ρ d.J= -(ρ (d.y 0)*ρ (d.w 3)+ρ (d.w 0)*ρ (d.y 3))
  linear_combination h/512

#print axioms second_slope_integral
#print axioms second_slope_residue

end
end MultiplicationBudget.BReflection.Semilinear

