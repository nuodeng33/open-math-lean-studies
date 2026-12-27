import SecondPoleLinkPeakDirectionDeterminant

/- Clearing the unbounded affine coordinate for the x=r=1 corner.
The three proportionalities are polynomial identities in integral variables.
Only their unit coefficients will be inverted in the valuation subring. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing


section
variable {K F : Type} [CommRing K] [CommRing F]
def detTwo (A L : K) (z : Fin 11→K) : K :=
  648*A^6*L^2*z 7 +
  -58320*A^4*L*z 0*z 7 +
  19440*A^2*z 0^2*z 7 +
  -29160*A^4*L*z 1*z 7 +
  19440*A^2*z 0*z 1*z 7 +
  6480*A^2*z 1^2*z 7 +
  4320*A^3*L*z 2*z 7 +
  -108*z 2^2*z 7 +
  -184896*A^6*L^3*z 8 +
  -1918080*A^4*L^2*z 0*z 8 +
  2021760*A^2*L*z 0^2*z 8 +
  -103680*z 0^3*z 8 +
  -959040*A^4*L^2*z 1*z 8 +
  2021760*A^2*L*z 0*z 1*z 8 +
  -155520*z 0^2*z 1*z 8 +
  414720*A^2*L*z 1^2*z 8 +
  -103680*z 0*z 1^2*z 8 +
  -20736*z 1^3*z 8 +
  172800*A^3*L^2*z 2*z 8 +
  -207360*A*L*z 0*z 2*z 8 +
  -103680*A*L*z 1*z 2*z 8 +
  4320*L*z 2^2*z 8 +
  -3456*A^4*L^2*z 9 +
  -15552*A^2*L*z 0*z 9 +
  5184*z 0^2*z 9 +
  -38880*A^2*L*z 1*z 9 +
  12960*z 0*z 1*z 9 +
  4320*z 1^2*z 9 +
  -2592*z 1*z 10

#print axioms detTwo

theorem det_original_2 (A L : K) (z : Fin 11→K) :
    liftRow A L z 2=detTwo A L z+2592*z 9*z 4 := by
  have h : (polys 2).map (powerTerm 2)=[
    ⟨648,6,2,0,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨-58320,4,1,1,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨19440,2,0,2,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨-29160,4,1,0,1,0,0,0,0,0,1,0,0,0⟩,
    ⟨19440,2,0,1,1,0,0,0,0,0,1,0,0,0⟩,
    ⟨6480,2,0,0,2,0,0,0,0,0,1,0,0,0⟩,
    ⟨4320,3,1,0,0,1,0,0,0,0,1,0,0,0⟩,
    ⟨-108,0,0,0,0,2,0,0,0,0,1,0,0,0⟩,
    ⟨-184896,6,3,0,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-1918080,4,2,1,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨2021760,2,1,2,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-103680,0,0,3,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-959040,4,2,0,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨2021760,2,1,1,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨-155520,0,0,2,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨414720,2,1,0,2,0,0,0,0,0,0,1,0,0⟩,
    ⟨-103680,0,0,1,2,0,0,0,0,0,0,1,0,0⟩,
    ⟨-20736,0,0,0,3,0,0,0,0,0,0,1,0,0⟩,
    ⟨172800,3,2,0,0,1,0,0,0,0,0,1,0,0⟩,
    ⟨-207360,1,1,1,0,1,0,0,0,0,0,1,0,0⟩,
    ⟨-103680,1,1,0,1,1,0,0,0,0,0,1,0,0⟩,
    ⟨4320,0,1,0,0,2,0,0,0,0,0,1,0,0⟩,
    ⟨-3456,4,2,0,0,0,0,0,0,0,0,0,1,0⟩,
    ⟨-15552,2,1,1,0,0,0,0,0,0,0,0,1,0⟩,
    ⟨5184,0,0,2,0,0,0,0,0,0,0,0,1,0⟩,
    ⟨-38880,2,1,0,1,0,0,0,0,0,0,0,1,0⟩,
    ⟨12960,0,0,1,1,0,0,0,0,0,0,0,1,0⟩,
    ⟨4320,0,0,0,2,0,0,0,0,0,0,0,1,0⟩,
    ⟨2592,0,0,0,0,0,0,1,0,0,0,0,1,0⟩,
    ⟨-2592,0,0,0,1,0,0,0,0,0,0,0,0,1⟩] := by decide +kernel
  rw [powerTerms,h]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,powerValue,
    pow_zero,pow_one,mul_one,one_mul,add_zero,Int.cast_neg,Int.cast_ofNat]
  unfold detTwo
  ring

#print axioms det_original_2


def leadW (L : K) (z : Fin 11→K) := -1296*L+12960*z 0+6480*z 1
def leadB (L : K) (z : Fin 11→K) :=
  31104*L^2+518400*L*z 0-311040*z 0^2+259200*L*z 1-311040*z 0*z 1-51840*z 1^2
def slopeB (L : K) (z : Fin 11→K) :=
  259200*L-311040*z 0-155520*z 1+7776*z 2

def denomR (L : K) (z : Fin 11→K) :=
  (leadW L z*slopeB L z-6480*leadB L z)*detOne 1 L z
def restR (L : K) (z : Fin 11→K) := 2592*detThree 1 L z-7776*detTwo 1 L z
def numW (L : K) (z : Fin 11→K) :=
  -1728*z 9*detOne 1 L z*slopeB L z-leadB L z*restR L z
def numB (L : K) (z : Fin 11→K) :=
  1728*z 9*detOne 1 L z*6480+leadW L z*restR L z

theorem lead_relations (L : K) (z : Fin 11→K) (p : ∀ j,liftRow 1 L z j=0) :
    leadW L z*z 7+leadB L z*z 8+1728*z 2*z 9=0 ∧
    detOne 1 L z+2592*z 2*z 4=0 ∧ detTwo 1 L z+2592*z 9*z 4=0 ∧
    detThree 1 L z+(6480*z 7+slopeB L z*z 8+7776*z 9)*z 4=0 := by
  have h := p 0
  have k := p 3
  rw [det_original_0] at h
  rw [det_original_3] at k
  refine ⟨?_,(det_original_1 1 L z).symm.trans (p 1),
    (det_original_2 1 L z).symm.trans (p 2),?_⟩
  · unfold leadW leadB
    unfold detBase at h
    linear_combination h
  unfold slopeB
  unfold detSlope at k
  linear_combination k

theorem rat_equations (L : K) (z : Fin 11→K) (p : ∀ j,liftRow 1 L z j=0) :
    detOne 1 L z*z 9=z 2*detTwo 1 L z ∧
    denomR L z*z 7=z 2*numW L z ∧ denomR L z*z 8=z 2*numB L z := by
  obtain ⟨e0,e1,e2,e3⟩ := lead_relations L z p
  have k : detOne 1 L z*(6480*z 7+slopeB L z*z 8)=z 2*restR L z := by
    unfold restR
    linear_combination (6480*z 7+slopeB L z*z 8)*e1+7776*z 2*e2-2592*z 2*e3
  refine ⟨?_,?_,?_⟩
  · linear_combination z 9*e1-z 2*e2
  · unfold denomR numW
    linear_combination detOne 1 L z*slopeB L z*e0-leadB L z*k
  unfold denomR numB
  linear_combination leadW L z*k-6480*detOne 1 L z*e0

theorem mapR (φ : K→+*F) (L : K) (z : Fin 11→K) :
    φ (detOne 1 L z)=detOne 1 (φ L) (φ ∘ z) ∧
    φ (detTwo 1 L z)=detTwo 1 (φ L) (φ ∘ z) ∧
    φ (denomR L z)=denomR (φ L) (φ ∘ z) ∧
    φ (numW L z)=numW (φ L) (φ ∘ z) ∧ φ (numB L z)=numB (φ L) (φ ∘ z) := by
  simp only [detOne,detTwo,denomR,numW,numB,restR,detThree,leadW,leadB,slopeB,
    Function.comp_apply,map_pow,map_mul,map_add,map_sub,map_neg,map_ofNat,map_one,and_self]
end

#print axioms leadW
#print axioms leadB
#print axioms slopeB
#print axioms denomR
#print axioms restR
#print axioms numW
#print axioms numB
#print axioms lead_relations
#print axioms rat_equations
#print axioms mapR

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
