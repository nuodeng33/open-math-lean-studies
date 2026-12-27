import FirstPeakOcticLabelsContext
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp

/-! Denominator-cleared chart 5 of the two label tests. Both identities keep the original independent label 19. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Label
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 56000

namespace SecondSmall
open IsLocalRing
variable {R F : Type} [CommRing R] [Field F]

def leading (v : Fin 31 → R) (L z x : R) :=
    98304*(v 23)*x-196608*(v 26)*z+8847360*(v 28)*x*z+172032*(v 28)*(v 30)*z
    -196608*(v 25)*x^2-73728*(v 25)*x*(v 30)-73728*(v 26)*(v 29)*x+172032*(v 28)*(v 29)*x^2
    +64512*(v 28)*(v 29)*x*(v 30)+294912*L^2*(v 27)*x^3+221184*L^2*(v 27)*x^2*(v 30)+41472*L^2*(v 27)*x*(v 30)^2
    +19660800*L^2*x^3*z+7372800*L^2*x^2*(v 30)*z-2764800*L^2*x*(v 30)^2*z-53760*L^2*(v 30)^3*z
    +491520*L^2*(v 29)*x^4-258048*L^2*(v 29)*x^3*(v 30)-204288*L^2*(v 29)*x^2*(v 30)^2-38976*L^2*(v 29)*x*(v 30)^3

def tail (v : Fin 31 → R) (L z x : R) :=
    196608*(v 19)*x+196608*(v 22)*z-131072*(v 24)*(v 27)*x-393216*(v 24)*x*z
    -147456*(v 24)*(v 30)*z-196608*(v 23)*(v 28)*x-122880*(v 22)*(v 29)*x+196608*(v 21)*x^2
    -122880*(v 21)*x*(v 30)-131072*(v 25)*(v 26)*x-147456*(v 24)*(v 29)*x^2+206848*(v 24)*(v 29)*x*(v 30)
    +131072*(v 28)^2*(v 27)*x-3145728*(v 28)^2*x*z+262144*(v 28)*(v 25)*x*(v 30)+262144*(v 28)*(v 26)*(v 29)*x
    -344064*(v 28)^2*(v 29)*x*(v 30)-196608*L^2*(v 23)*x^2*(v 30)+122880*L^2*(v 23)*x*(v 30)^2-131072*L^2*(v 26)*(v 27)*x^2
    +212992*L^2*(v 26)*(v 27)*x*(v 30)+589824*L^2*(v 26)*x^2*z+442368*L^2*(v 26)*x*(v 30)*z+82944*L^2*(v 26)*(v 30)^2*z
    -196608*L^2*(v 28)*(v 27)*x^3+114688*L^2*(v 28)*(v 27)*x^2*(v 30)-322560*L^2*(v 28)*(v 27)*x*(v 30)^2-13762560*L^2*(v 28)*x^3*z
    -6045696*L^2*(v 28)*x^2*(v 30)*z+1665024*L^2*(v 28)*x*(v 30)^2*z-37632*L^2*(v 28)*(v 30)^3*z-65536*L^2*(v 25)*x^4
    +122880*L^2*(v 25)*x^3*(v 30)+119808*L^2*(v 25)*x^2*(v 30)^2-106880*L^2*(v 25)*x*(v 30)^3+24576*L^2*(v 26)*(v 29)*x^3
    +280576*L^2*(v 26)*(v 29)*x^2*(v 30)-291456*L^2*(v 26)*(v 29)*x*(v 30)^2-311296*L^2*(v 28)*(v 29)*x^4+43008*L^2*(v 28)*(v 29)*x^3*(v 30)
    -213248*L^2*(v 28)*(v 29)*x^2*(v 30)^2+389088*L^2*(v 28)*(v 29)*x*(v 30)^3+131072*L^4*(v 27)*x^5-131072*L^4*(v 27)*x^4*(v 30)
    -61440*L^4*(v 27)*x^3*(v 30)^2-94208*L^4*(v 27)*x^2*(v 30)^3+94880*L^4*(v 27)*x*(v 30)^4+2359296*L^4*x^5*z
    -12288000*L^4*x^4*(v 30)*z+1843200*L^4*x^3*(v 30)^2*z+1889280*L^4*x^2*(v 30)^3*z-219840*L^4*x*(v 30)^4*z
    +9576*L^4*(v 30)^5*z-98304*L^4*(v 29)*x^6-421888*L^4*(v 29)*x^5*(v 30)+226304*L^4*(v 29)*x^4*(v 30)^2
    +67200*L^4*(v 29)*x^3*(v 30)^3+88648*L^4*(v 29)*x^2*(v 30)^4-87731*L^4*(v 29)*x*(v 30)^5

theorem leading_map (φ : R →+* F) (v : Fin 31 → R) (L z x : R) :
    φ (leading v L z x)=leading (φ ∘ v) (φ L) (φ z) (φ x) := by
  simp [leading,map_ofNat]

theorem tail_map (φ : R →+* F) (v : Fin 31 → R) (L z x : R) :
    φ (tail v L z x)=tail (φ ∘ v) (φ L) (φ z) (φ x) := by
  simp [tail,map_ofNat]

variable {K E : Type} [Field K] [CharZero K] [Field E] [CharZero E]
    {A : ValuationSubring K} {φ : E →+* ResidueField A}
    {v : Fin 31 → K} {y : Fin 31 → E} {L a b μ : K}

theorem leading_read (v : Fin 31 → K) (L a b : K) :
    leading v L (a*b) a=(196608*(a))*secondPhi v L a b := by
  unfold leading secondPhi m27
  ring

theorem tail_read (v : Fin 31 → K) (L a b μ : K) :
    (196608*(a))*(μ*secondPsi v L a b)=(μ)*tail v L (a*b) a := by
  unfold tail secondPsi m27
  ring

omit [CharZero K] in
theorem survives (h : Context A φ y v L a b) (u : E) :
    leading y 0 (-(m27 y)/120) u≠0 := by
  intro e
  unfold leading at e
  apply second_tied h.ind h.odd u
  unfold eq2 linear2 short26 m27
  unfold m27 at e
  linear_combination 5*e/8192

theorem compare (h : Context A φ y v L a b) (ha : A.valuation a≤1)
    (sm : A.valuation (μ)<1) :
    A.valuation (μ*secondPsi v L a b)<A.valuation (secondPhi v L a b) := by
  choose V up down using (show ∀ i, ∃ r : A, A.subtype r=v i ∧ residue A r=φ (y i) from h.labels)
  obtain ⟨s,ls,rs⟩ := vanishing (φ:=φ) h.small
  obtain ⟨z,lz,rz⟩ := h.mixed
  obtain ⟨u,x,lx,rx⟩ := h.physical ha
  have up' : A.subtype ∘ V=v := funext up
  have down' : residue A ∘ V=φ ∘ y := funext down
  refine key (φ:=φ) (c:=196608*(a)) sm ?_ (survives h u) ?_
  swap
  · exact ⟨tail V s z x,by rw [tail_map,up',ls,lz,lx];exact tail_read v L a b μ⟩
  refine ⟨leading V s z x,?_,?_⟩
  · rw [leading_map,up',ls,lz,lx]
    exact leading_read v L a b
  rw [leading_map,down',rs,rz,rx,leading_map φ]

#print axioms leading_read
#print axioms tail_read
#print axioms survives
#print axioms compare
end SecondSmall
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Label
