import SecondPoleLinkPeakExtraWeight
import SecondPoleLinkPeakWideFrame

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 1600000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (μ : K)

theorem wide_main_rest (a d y w m n q p j z : K)
    (nat : ∀ k : ℕ, v (k:K)≤1) (sm : v μ<1)
    (ha : v μ*v a^2<1) (hd : v μ*v d<1) (hy : v y≤1) (hw : v w≤1)
    (hm : v m≤1) (hn : v n≤1) (hq : v q≤1) (hp : v p≤1) (hj : v j≤1) (hz : v z≤1) :
    SmallAt v μ (slopeMain a d y m z) ∧
      SmallAt v μ (4*slopeRest a d y w m n q p j z-7*w*y^3*z^2) := by
  have k (l : ℕ) : SmallAt v μ (l:K) := SmallAt.bounded sm (nat l)
  have a2 : SmallAt v μ (a^2) := by unfold SmallAt;rwa [map_pow]
  have d0 : SmallAt v μ d := hd
  have a0 := SmallAt.first sm ha
  have z2 : v (z^2)≤1 := by rw [map_pow];exact pow_le_one₀ zero_le hz
  have y2 : v (y^2)≤1 := by rw [map_pow];exact pow_le_one₀ zero_le hy
  have y3 : v (y^3)≤1 := by rw [map_pow];exact pow_le_one₀ zero_le hy
  have k4 := nat 4
  have h7 := nat 7
  have k7 := k 7
  have k64 := k 64
  have k192 := nat 192
  have k144 := nat 144
  have k128 := nat 128
  have k42 := k 42
  have k27 := k 27
  have k48 := k 48
  have k12800 := nat 12800
  have k4800 := nat 4800
  have k15360 := nat 15360
  have k5760 := k 5760
  have k1800 := k 1800
  norm_num only [Nat.cast_ofNat] at k4 h7 k7 k64 k192 k144 k128 k42 k27 k48 k12800 k4800 k15360 k5760 k1800
  constructor
  · exact ((((a2.left k12800).add (((a0.left k4800).right hz).right hy)).sub
      (d0.left k15360)).add (k5760.right hm)).sub ((k1800.right z2).right y2)
  have e : SmallAt v μ (slopeRest a d y w m n q p j z) :=
    ((((((((k64.right hj).add ((a2.left k192).right hn)).add
       ((((a0.left k144).right hz).right hn).right hy)).sub
       ((((a0.left h7).right hz).right hw).right y2)).sub ((d0.left k128).right hn)).add
       (((k42.right hm).right hw).right hy)).add (((k27.right z2).right hn).right y2)).sub
       ((k48.right hp).right hy)).sub ((k48.right hw).right hq)
  exact (e.left k4).sub (((k7.right hw).right y3).right z2)

#print axioms wide_main_rest
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 1800000
variable {E R Γ : Type} [Field E] [CharZero E] [CommRing R] [IsLocalRing R]
  [LinearOrderedCommGroupWithZero Γ] (v : Valuation E Γ)
  (i : R→+*E) (hi : Function.Injective i)
  (hv : ∀ x, (∃ a, i a=x) ↔ v x≤1)
local notation "ρ" => IsLocalRing.residue R

include hi hv in
theorem wide_intercept (μ A B a b J z w y m n p q : E)
    (ha : A≠0) (hb : B≠0) (hc : v z≤v A*v B)
    (hm : SmallAt v μ m) (hn : SmallAt v μ n)
    (hz : v z≤1) (hq : v q≤1) (hy : v y≤1)
    (half : v 512=1)
    (hsmall : v μ*v z<v A)
    (r s u l : R)
    (er : i r=a/A) (es : i s=b/B) (eu : i u=μ*(-w/8)*A^2/B) (el : i l=μ*p/B)
    (h : 512*(J+a*p+b*z*q)=4*a*b*m+z*n+1280*a^3*w-140*b*z^3*y^3) :
    ∃ x : R, i x=μ*J/(A*B) ∧ ρ x= -(ρ r*ρ l+20*ρ r^3*ρ u) := by
  have va := pos_of_ne_zero ((_root_.map_ne_zero v).mpr ha)
  have vb := pos_of_ne_zero ((_root_.map_ne_zero v).mpr hb)
  have im : v (μ*m)<1 := by rw [map_mul];exact hm
  have jn : v (μ*n)<1 := by rw [map_mul];exact hn
  have e : v (μ*z/A)<1 := by rw [map_div₀,map_mul];exact (div_lt_one₀ va).mpr hsmall
  obtain ⟨M,kM⟩ := (hv _).mpr im.le
  obtain ⟨N,kN⟩ := (hv _).mpr jn.le
  obtain ⟨C,kC⟩ := (hv (z/(A*B))).mpr (by
    rw [map_div₀,map_mul];exact (div_le_one₀ (mul_pos va vb)).mpr hc)
  obtain ⟨V,kV⟩ := (hv _).mpr e.le
  obtain ⟨Z,kZ⟩ := (hv _).mpr hz
  obtain ⟨Q,kQ⟩ := (hv _).mpr hq
  obtain ⟨Y,kY⟩ := (hv _).mpr hy
  obtain ⟨D,kD⟩ := (hv ((512:E)⁻¹)).mpr (by rw [map_inv₀,half,inv_one])
  let x := D*(4*r*s*M+C*N-140*V*s*Z^2*Y^3)-s*V*Q-(r*l+20*r^3*u)
  refine ⟨x,?_,?_⟩
  · unfold x
    simp only [map_mul,map_sub,map_add,map_pow,map_ofNat,er,es,eu,el,kM,kN,kC,kV,kZ,kQ,kY,kD]
    linear_combination (norm := (field_simp;ring)) -(μ/(512*A*B))*h
  have m0 : ρ M=0 := strict_zero v i hi hv M (by rw [kM];exact im)
  have n0 : ρ N=0 := strict_zero v i hi hv N (by rw [kN];exact jn)
  have v0 : ρ V=0 := strict_zero v i hi hv V (by rw [kV];exact e)
  simp [x,m0,n0,v0,map_ofNat]

#print axioms wide_intercept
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


theorem SecondWide.slope {q : SecondActualPrime} (d : SecondWide q) (h : d.Valid) :
    let i := primeToField (secondIdeal q)
    let r := IsLocalRing.residue (secondDVR q)
    ∃ J : secondDVR q, i J=d.μ*secondFiniteActualH1.snd/(d.A*d.B) ∧
      r J= -(r (d.a 0)*r (d.b 4)+20*r (d.a 0)^3*r (d.b 3)) := by
  let v := secondV q
  let i := primeToField (secondIdeal q)
  let z := secondOriginalEvenRow
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ a, i a=x) ↔ v x≤1 := second_scalar_local_iff q
  obtain ⟨_,ha,hb,_,_,_,_,sm,_,ld,mx,_,_,sq,small,ea,_,eb,_,_,_,_,ab,_⟩ := h
  have nat (k : ℕ) : v (k:PencilSource)≤1 := by
    by_cases e : k=0
    · rw [e,Nat.cast_zero,map_zero];exact zero_le
    exact (secondAdic_nat_unit q k e).le
  have y (j : Fin 31) : v (secondTrueY j)≤1 := (secondAdic_trueLabels_unit q j).le
  have l : v actualSecondShiftedA≤v d.A := (le_max_left _ _).trans mx.ge
  have l' : v d.μ*v actualSecondShiftedA^2<1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le l _) zero_le).trans_lt sq
  have t := (secondAdic_trueParam_small q).le
  have b : SmallAt v d.μ secondMain ∧ SmallAt v d.μ secondRest :=
    wide_main_rest v d.μ _ z.d _ _ _ _ _ _ _ _ nat sm l' ld (y 30) (y 29) (y 28)
      (second_intermediate_units q).1.le (y 26) (y 25) (y 23) t
  have h512 : v 512=1 := by simpa using secondAdic_nat_unit q 512 (by decide)
  exact wide_intercept v i hi hv d.μ d.A d.B actualSecondShiftedA secondFiniteShiftedB
    secondFiniteActualH1.snd trueParam (secondTrueY 29) (secondTrueY 30) secondMain secondRest
    (Q secondTrueY true) (Q secondTrueY false) ha hb ab b.1 b.2 t
    (second_intermediate_units q).2.1.le (y 30) h512 small _ _ _ _ (ea 0) (eb 0) (eb 3)
    (eb 4) second_slope_split

#print axioms SecondWide.slope

end
end MultiplicationBudget.BReflection.Semilinear
