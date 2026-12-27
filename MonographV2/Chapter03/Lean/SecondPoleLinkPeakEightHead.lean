import SecondPoleLinkPeakEightBands
import SecondPoleLinkPeakWideRead
import SecondPoleLinkPeakWideCritical
import SecondPoleLinkPeakExtraOcticSum

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 1800000
variable {E R Γ : Type} [Field E] [CharZero E] [CommRing R] [IsLocalRing R]
  [LinearOrderedCommGroupWithZero Γ] (v : Valuation E Γ)
  (i : R→+*E) (hi : Function.Injective i)
  (hv : ∀ x, (∃ a, i a=x) ↔ v x≤1)
local notation "ρ" => IsLocalRing.residue R

include hi hv in
theorem octic_intercept (μ A B a b J z w y m n p q : E)
    (ha : A≠0) (hb : B≠0) (hc : v z≤v A*v B)
    (hm : SmallAt v μ m) (hn : SmallAt v μ n)
    (hz : v z<1) (hy : v y≤1)
    (half : v 512=1)
    (hsmall : v μ*v z≤v A)
    (r s u l t : R)
    (er : i r=a/A) (es : i s=b/B) (eu : i u=μ*(-w/8)*A^2/B) (el : i l=μ*p/B)
    (et : i t=μ*z*q/A)
    (h : 512*(J+a*p+b*z*q)=4*a*b*m+z*n+1280*a^3*w-140*b*z^3*y^3) :
    ∃ x : R, i x=μ*J/(A*B) ∧ ρ x= -(ρ r*ρ l+20*ρ r^3*ρ u+ρ s*ρ t) := by
  have va := pos_of_ne_zero ((_root_.map_ne_zero v).mpr ha)
  have vb := pos_of_ne_zero ((_root_.map_ne_zero v).mpr hb)
  have im : v (μ*m)<1 := by rw [map_mul];exact hm
  have jn : v (μ*n)<1 := by rw [map_mul];exact hn
  have e : v (μ*z/A)≤1 := by rw [map_div₀,map_mul];exact (div_le_one₀ va).mpr hsmall
  obtain ⟨M,kM⟩ := (hv _).mpr im.le
  obtain ⟨N,kN⟩ := (hv _).mpr jn.le
  obtain ⟨C,kC⟩ := (hv (z/(A*B))).mpr (by
    rw [map_div₀,map_mul];exact (div_le_one₀ (mul_pos va vb)).mpr hc)
  obtain ⟨V,kV⟩ := (hv _).mpr e
  obtain ⟨Z,kZ⟩ := (hv _).mpr hz.le
  obtain ⟨Y,kY⟩ := (hv _).mpr hy
  obtain ⟨D,kD⟩ := (hv ((512:E)⁻¹)).mpr (by rw [map_inv₀,half,inv_one])
  let x := D*(4*r*s*M+C*N-140*V*s*Z^2*Y^3)-(r*l+20*r^3*u+s*t)
  refine ⟨x,?_,?_⟩
  · unfold x
    simp only [map_mul,map_sub,map_add,map_pow,map_ofNat,er,es,eu,el,kM,kN,kC,kV,kZ,et,kY,kD]
    linear_combination (norm := (field_simp;ring)) -(μ/(512*A*B))*h
  have m0 : ρ M=0 := strict_zero v i hi hv M (by rw [kM];exact im)
  have n0 : ρ N=0 := strict_zero v i hi hv N (by rw [kN];exact jn)
  have z0 : ρ Z=0 := strict_zero v i hi hv Z (by rw [kZ];exact hz)
  simp [x,m0,n0,z0,map_ofNat]

#print axioms octic_intercept
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance octicPeakEightSlope1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance octicPeakEightSlope2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance octicPeakEightSlope3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance octicPeakEightSlope4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance octicPeakEightSlope5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance octicPeakEightSlope6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance octicPeakEightSlope7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance octicPeakEightSlope8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance octicPeakEightSlope9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


def secondOcticMain :=
  slopeMain actualSecondShiftedA 0 (secondTrueY 30) (secondTrueY 28) trueParam

def secondOcticRest :=
  let y := secondTrueY
  4*slopeRest actualSecondShiftedA 0 (y 30) (y 29) (y 28)
    secondN (y 26) (y 25) (y 23) trueParam - 7*y 29*(y 30)^3*trueParam^2

def secondOcticSlope :=
  secondFiniteActualH1.snd+secondOriginalEvenRow.d*secondFiniteActualH.snd

theorem second_octic_split :
    let a := actualSecondShiftedA
    let b := secondFiniteShiftedB
    let y := secondTrueY
    let l := trueParam
    512*(secondOcticSlope+a*Q y true+b*l*Q y false) =
      4*a*b*secondOcticMain + l*secondOcticRest + 1280*a^3*y 29-140*b*l^3*(y 30)^3 := by
  have k := second_slope_split
  dsimp only [secondOcticSlope,secondOcticMain,secondOcticRest,slopeMain,slopeRest]
  rw [second_normal_top]
  dsimp only [secondMain,secondRest,slopeMain,slopeRest] at k
  linear_combination k

/-- Retain the dH contribution before reducing. In particular, the
second auxiliary linear column need not vanish in the odd chart. -/
theorem OcticFrame.Valid.slope {q : SecondActualPrime} {μ σ : PencilSource}
    {d : OcticFrame q} (h : d.Valid μ σ) :
    let i := primeToField (secondIdeal q)
    let r := IsLocalRing.residue (secondDVR q)
    ∃ J : secondDVR q, i J=μ*secondOcticSlope/(d.A*d.B) ∧
      r J= -(r (d.a 0)*r (d.b 4)+20*r (d.a 0)^3*r (d.b 3)+r (d.b 0)*r (d.a 3)) := by
  let v := secondV q
  let i := primeToField (secondIdeal q)
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ a, i a=x) ↔ v x≤1 := second_scalar_local_iff q
  have nat (k : ℕ) : v (k:PencilSource)≤1 := by
    by_cases e : k=0
    · rw [e,Nat.cast_zero,map_zero];exact zero_le
    exact (secondAdic_nat_unit q k e).le
  have y (j : Fin 31) : v (secondTrueY j)≤1 := (secondAdic_trueLabels_unit q j).le
  have l : v actualSecondShiftedA≤v d.A := h.boundA 0
  have l' : v μ*v actualSecondShiftedA^2<1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le l _) zero_le).trans_lt h.small
  have t := secondAdic_trueParam_small q
  have b : SmallAt v μ secondOcticMain ∧ SmallAt v μ secondOcticRest :=
    wide_main_rest v μ _ 0 _ _ _ _ _ _ _ _ nat h.scale.less l'
      (by rw [map_zero,mul_zero];exact zero_lt_one) (y 30) (y 29) (y 28)
      (second_intermediate_units q).1.le (y 26) (y 25) (y 23) t.le
  have h512 : v 512=1 := by simpa using secondAdic_nat_unit q 512 (by decide)
  exact octic_intercept v i hi hv μ d.A d.B actualSecondShiftedA secondFiniteShiftedB
    secondOcticSlope trueParam (secondTrueY 29) (secondTrueY 30) secondOcticMain secondOcticRest
    (Q secondTrueY true) (Q secondTrueY false) h.na h.nb h.param b.1 b.2 t (y 30)
    h512 h.aQ _ _ _ _ _ (h.upper 0) (h.lower 0) (h.lower 3) (h.lower 4) (h.upper 3)
    second_octic_split

#print axioms secondOcticMain
#print axioms secondOcticRest
#print axioms secondOcticSlope
#print axioms second_octic_split
#print axioms OcticFrame.Valid.slope

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance octicPeakEightIntercept1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance octicPeakEightIntercept2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance octicPeakEightIntercept3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance octicPeakEightIntercept4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance octicPeakEightIntercept5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance octicPeakEightIntercept6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance octicPeakEightIntercept7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance octicPeakEightIntercept8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance octicPeakEightIntercept9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


variable {q : SecondActualPrime} {μ σ : PencilSource} {d : OcticFrame q}

def secondOcticLinear :=
  let a := actualSecondShiftedA
  let b := secondFiniteShiftedB
  a*Q secondTrueY true+20*a^3*(-secondTrueY 29/8)+b*trueParam*Q secondTrueY false

def secondOcticLead :=
  let e := secondOriginalEvenRow.d
  e^2*secondFiniteActualH.snd+2*e*secondOcticLinear

theorem second_octic_lead : Window.Octic.leading secondWideRaw=secondOcticLead := by
  rw [secondOcticLead,second_normal_top]
  rfl

theorem OcticFrame.Valid.minor (h : d.Valid μ σ) :
    let v := secondV q
    v (μ^2*(3*secondFiniteActualH0.snd-2*secondOriginalEvenRow.f*secondOriginalOddRow.g+
      3*secondOcticLead))<v d.A*v d.B := by
  let v := secondV q
  have hp := mul_pos (pos_of_ne_zero ((_root_.map_ne_zero v).mpr h.na))
    (pos_of_ne_zero ((_root_.map_ne_zero v).mpr h.nb))
  have e : Window.Octic.Bounds v μ (v d.A) (v d.B) secondWideRaw :=
    ⟨hp,h.scale.less,h.boundA 0,h.boundB 0,secondAdic_trueParam_small q,
      fun j=>(secondAdic_trueLabels_unit q j).le,fun j=>secondAdic_nat_unit q j,h.param,h.bQ,
      h.aQ,h.small,h.bP,h.scale.speed⟩
  have three : v 3=1 := by simpa using secondAdic_nat_unit q 3 (by decide)
  dsimp only
  rw [second_wide_constant,←second_octic_lead,←mul_add,mul_left_comm,map_mul,three,one_mul]
  exact e.minor

def OcticFrame.topH (d : OcticFrame q) :=
  120*d.a 0*d.b 0+d.b 5

def OcticFrame.topT (d : OcticFrame q) :=
  d.a 0*d.b 4+20*(d.a 0)^3*d.b 3+d.b 0*d.a 3

theorem OcticFrame.Valid.recover (h : d.Valid μ σ) :
    let i := primeToField (secondIdeal q)
    i d.topH=secondFiniteActualH.snd/(d.A*d.B) ∧
      i d.topT=μ*secondOcticLinear/(d.A*d.B) ∧
      i (d.b 6)=μ*secondOriginalEvenRow.x*secondFiniteActualH.snd/(d.A*d.B) := by
  let i := primeToField (secondIdeal q)
  have ha : i (d.a 0)=actualSecondShiftedA/d.A := h.upper 0
  have hb : i (d.b 0)=secondFiniteShiftedB/d.B := h.lower 0
  have hn : i (d.b 5)=trueParam*secondN/d.A/d.B := h.lower 5
  have he : i (d.b 6)=μ*(secondOriginalEvenRow.x*secondFiniteActualH.snd)/d.A/d.B := h.lower 6
  have hp : i (d.b 3)=μ*(-secondTrueY 29/8)*d.A^2/d.B := h.lower 3
  have hq : i (d.b 4)=μ*Q secondTrueY true/d.B := h.lower 4
  have hl : i (d.a 3)=μ*trueParam*Q secondTrueY false/d.A := h.upper 3
  have na := h.na
  have nb := h.nb
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [OcticFrame.topH,map_add,map_mul,map_mul,map_ofNat,ha,hb,hn,second_normal_top]
    field_simp
  · unfold i at ha hb hp hq hl
    simp only [OcticFrame.topT,secondOcticLinear,map_add,map_mul,map_pow,map_ofNat,ha,hb,hp,hq,hl]
    field_simp
  rw [he]
  field_simp

#print axioms secondOcticLinear
#print axioms secondOcticLead
#print axioms second_octic_lead
#print axioms OcticFrame.Valid.minor
#print axioms OcticFrame.topH
#print axioms OcticFrame.topT
#print axioms OcticFrame.Valid.recover

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 2400000
variable {F R Γ : Type} [Field F] [CommRing R] [IsLocalRing R]
    [CharZero (IsLocalRing.ResidueField R)] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F Γ) (i : R →+* F) (hinj : Function.Injective i)
    (hv : ∀ x, (∃ a, i a = x) ↔ v x ≤ 1)
local notation "ρ" => IsLocalRing.residue R

include hinj hv in
theorem octic_scaled (x f g d L H h₀ h₁ A B μ : F)
    (na : A≠0) (nb : B≠0) (h : H*x^2=6*h₀+6*x*h₁)
    (sm : v (μ^2*(3*h₀-2*f*g+3*(d^2*H+2*d*L)))<v A*v B)
    (D X₀ Y₀ H₀ T₀ η J : R)
    (hd : i D=μ*d) (hf : i X₀=μ*f/A) (hg : i Y₀=μ*g/B)
    (hH : i H₀=H/(A*B)) (ht : i T₀=μ*L/(A*B)) (he : i η=μ*x*H/(A*B))
    (hj : i J=μ*(h₁+d*H)/(A*B)) (rj : ρ J= -ρ T₀) :
    (1<v (μ*x) ∧ ρ H₀=0 ∧ ρ η= -6*ρ T₀) ∨
      ∃ X : R, i X=μ*x ∧ ρ η=ρ X*ρ H₀ ∧
        -ρ H₀*((ρ X)^2+6*ρ D*ρ X+6*(ρ D)^2)/6+2*ρ X₀*ρ Y₀/3-
          (ρ X+2*ρ D)*ρ T₀=0 := by
  have hp := pos_of_ne_zero ((_root_.map_ne_zero v).mpr (mul_ne_zero na nb))
  have hl : v (μ^2*(3*h₀-2*f*g+3*(d^2*H+2*d*L))/(A*B))<1 := by
    rw [map_div₀,div_lt_one₀ hp,map_mul v A B]
    exact sm
  obtain ⟨E,hE⟩ := (hv _).mpr hl.le
  have hr : ρ E=0 := strict_zero v i hinj hv E (by rw [hE];exact hl)
  have hh : i η=μ*x*i H₀ := by rw [he,hH];ring
  let K := 4*X₀*Y₀+2*E-6*(D^2*H₀+2*D*T₀)
  have hz : i (η-6*(J-D*H₀))*(μ*x)=i K := by
    simp only [K,map_sub,map_add,map_pow,map_mul,map_ofNat,he,hj,hd,hH,hf,hg,hE,ht]
    apply mul_left_cancel₀ (mul_ne_zero na nb)
    linear_combination (norm := (field_simp; ring)) μ^2*h
  rcases le_or_gt (v (μ*x)) 1 with hx|hx
  · obtain ⟨X,hX⟩ := (hv _).mpr hx
    have e : η=X*H₀ := hinj (by rw [map_mul,hX,hh])
    have k : (η-6*(J-D*H₀))*X=K := hinj (by rw [map_mul,hX,hz])
    rw [e] at k
    have u := congrArg ρ k
    simp only [K,map_add,map_sub,map_mul,map_pow,map_ofNat,hr,rj] at u
    exact Or.inr ⟨X,hX,by rw [e,map_mul],by linear_combination -u/6⟩
  have hxi : v ((μ*x)⁻¹)<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ hx
  have hx0 := (_root_.map_ne_zero v).mp (zero_lt_one.trans hx).ne'
  obtain ⟨Z,hZ⟩ := (hv _).mpr hxi.le
  have hzr : ρ Z=0 := strict_zero v i hinj hv Z (by rw [hZ];exact hxi)
  have e : H₀=Z*η := hinj (by rw [map_mul,hZ,hh,inv_mul_cancel_left₀ hx0])
  have k : η-6*(J-D*H₀)=K*Z := hinj (by
    rw [map_mul,hZ,←hz,mul_inv_cancel_right₀ hx0])
  have u := congrArg ρ k
  have z : ρ H₀=0 := by rw [e,map_mul,hzr,zero_mul]
  rw [map_sub,map_mul,map_ofNat,map_sub,map_mul,map_mul,hzr,mul_zero,rj,z] at u
  exact Or.inl ⟨hx,z,by linear_combination u⟩

#print axioms octic_scaled
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance octicPeakEightHead1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance octicPeakEightHead2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance octicPeakEightHead3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance octicPeakEightHead4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance octicPeakEightHead5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance octicPeakEightHead6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance octicPeakEightHead7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance octicPeakEightHead8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance octicPeakEightHead9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


variable {q : SecondActualPrime} {μ σ : PencilSource} {d : OcticFrame q}

def OcticFrame.Head (d : OcticFrame q) (μ : PencilSource) (D : secondDVR q) : Prop :=
  let v := secondV q
  let i := primeToField (secondIdeal q)
  let r := IsLocalRing.residue (secondDVR q)
  let H := r d.topH
  let T := r d.topT
  let η := r (d.b 6)
  let x := secondOriginalEvenRow.x
  (1<v (μ*x) ∧ H=0 ∧ η= -6*T) ∨
    ∃ X : secondDVR q, i X=μ*x ∧ η=r X*H ∧
      -H*((r X)^2+6*r D*r X+6*(r D)^2)/6+2*r (d.a 1)*r (d.b 1)/3-
        (r X+2*r D)*T=0

theorem OcticFrame.Valid.head (h : d.Valid μ σ) (D : secondDVR q)
    (e : primeToField (secondIdeal q) D=μ*secondOriginalEvenRow.d) : d.Head μ D := by
  let v := secondV q
  let i := primeToField (secondIdeal q)
  let r := IsLocalRing.residue (secondDVR q)
  let z := secondOriginalEvenRow
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ a, i a=x) ↔ v x≤1 := second_scalar_local_iff q
  obtain ⟨J,k,l⟩ := h.slope
  obtain ⟨hh,ht,he⟩ := h.recover
  have st : r J= -r d.topT := by
    simp only [OcticFrame.topT,map_add,map_mul,map_ofNat,map_pow]
    exact l
  exact octic_scaled v i hi hv z.x z.f secondOriginalOddRow.g z.d secondOcticLinear
    secondFiniteActualH.snd secondFiniteActualH0.snd secondFiniteActualH1.snd d.A d.B μ
    h.na h.nb secondFiniteActual_high_zero h.minor D (d.a 1) (d.b 1) d.topH d.topT
    (d.b 6) J e (h.upper 1) (h.lower 1) hh ht he k st

#print axioms OcticFrame.Head
#print axioms OcticFrame.Valid.head

end
end MultiplicationBudget.BReflection.Semilinear
