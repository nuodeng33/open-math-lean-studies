import FirstPeakOcticLabelsContext
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp

/-! Denominator-cleared chart 2 of the two label tests. Both identities keep the original independent label 19. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Label
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 56000

namespace FirstSmall
open IsLocalRing
variable {R F : Type} [CommRing R] [Field F]

def leading (v : Fin 31 → R) (L z x t : R) :=
    98304*(v 23)*x-196608*(v 26)*z+8847360*(v 28)*x*z+172032*(v 28)*(v 30)*z
    -196608*(v 25)*x^2-73728*(v 25)*x*(v 30)-73728*(v 26)*(v 29)*x-3932160*t^2*z
    +172032*(v 28)*(v 29)*x^2+64512*(v 28)*(v 29)*x*(v 30)+294912*(v 27)*x^3+221184*(v 27)*x^2*(v 30)
    +41472*(v 27)*x*(v 30)^2+19660800*x^3*z+7372800*x^2*(v 30)*z-2764800*x*(v 30)^2*z
    -53760*(v 30)^3*z+86016*L^2*(v 29)^2*z+491520*(v 29)*x^4-258048*(v 29)*x^3*(v 30)
    -204288*(v 29)*x^2*(v 30)^2-38976*(v 29)*x*(v 30)^3+21504*L^2*(v 29)^3*x

def tail (v : Fin 31 → R) (L z x t : R) :=
    196608*(v 19)*x+196608*(v 22)*z-131072*(v 24)*(v 27)*x-393216*(v 24)*x*z
    -147456*(v 24)*(v 30)*z-196608*(v 23)*(v 28)*x-122880*(v 22)*(v 29)*x+196608*(v 21)*x^2
    -122880*(v 21)*x*(v 30)-131072*(v 25)*(v 26)*x-196608*L*(v 25)*t*z-147456*(v 24)*(v 29)*x^2
    +206848*(v 24)*(v 29)*x*(v 30)-196608*(v 23)*x^2*(v 30)+122880*(v 23)*x*(v 30)^2+131072*(v 28)^2*(v 27)*x
    -3145728*(v 28)^2*x*z+262144*(v 28)*(v 25)*x*(v 30)+262144*(v 28)*(v 26)*(v 29)*x+2949120*(v 28)*t^2*z
    -131072*(v 26)*(v 27)*x^2+212992*(v 26)*(v 27)*x*(v 30)+589824*(v 26)*x^2*z+442368*(v 26)*x*(v 30)*z
    +82944*(v 26)*(v 30)^2*z-147456*L^2*(v 25)*(v 29)*z-65536*L^2*(v 27)^2*z+983040*L^2*(v 27)*z^2
    +35389440*L^2*z^3+172032*L*(v 28)*t*(v 29)*z+172032*L*t*(v 27)*(v 30)*z+2949120*L*t*(v 30)*z^2
    -344064*(v 28)^2*(v 29)*x*(v 30)-196608*(v 28)*(v 27)*x^3+114688*(v 28)*(v 27)*x^2*(v 30)-322560*(v 28)*(v 27)*x*(v 30)^2
    -13762560*(v 28)*x^3*z-6045696*(v 28)*x^2*(v 30)*z+1665024*(v 28)*x*(v 30)^2*z-37632*(v 28)*(v 30)^3*z
    -65536*(v 25)*x^4+122880*(v 25)*x^3*(v 30)+119808*(v 25)*x^2*(v 30)^2-106880*(v 25)*x*(v 30)^3
    +24576*(v 26)*(v 29)*x^3+280576*(v 26)*(v 29)*x^2*(v 30)-291456*(v 26)*(v 29)*x*(v 30)^2-921600*t^2*(v 30)^2*z
    +64512*L^2*(v 28)*(v 29)^2*z+103424*L^2*(v 25)*(v 29)^2*x+106496*L^2*(v 27)^2*(v 29)*x+344064*L^2*(v 27)*(v 29)*x*z
    +243712*L^2*(v 27)*(v 29)*(v 30)*z+1474560*L^2*(v 29)*x*z^2-860160*L^2*(v 29)*(v 30)*z^2-161280*L*t*(v 29)*(v 30)^2*z
    -311296*(v 28)*(v 29)*x^4+43008*(v 28)*(v 29)*x^3*(v 30)-213248*(v 28)*(v 29)*x^2*(v 30)^2+389088*(v 28)*(v 29)*x*(v 30)^3
    +131072*(v 27)*x^5-131072*(v 27)*x^4*(v 30)-61440*(v 27)*x^3*(v 30)^2-94208*(v 27)*x^2*(v 30)^3
    +94880*(v 27)*x*(v 30)^4+2359296*x^5*z-12288000*x^4*(v 30)*z+1843200*x^3*(v 30)^2*z
    +1889280*x^2*(v 30)^3*z-219840*x*(v 30)^4*z+9576*(v 30)^5*z-106624*L^2*(v 28)*(v 29)^3*x
    +121856*L^2*(v 27)*(v 29)^2*x^2-276864*L^2*(v 27)*(v 29)^2*x*(v 30)-258048*L^2*(v 29)^2*x^2*z-365568*L^2*(v 29)^2*x*(v 30)*z
    -150976*L^2*(v 29)^2*(v 30)^2*z-98304*(v 29)*x^6-421888*(v 29)*x^5*(v 30)+226304*(v 29)*x^4*(v 30)^2
    +67200*(v 29)*x^3*(v 30)^3+88648*(v 29)*x^2*(v 30)^4-87731*(v 29)*x*(v 30)^5-10752*L^2*(v 29)^3*x^3
    -122752*L^2*(v 29)^3*x^2*(v 30)+171416*L^2*(v 29)^3*x*(v 30)^2

theorem leading_map (φ : R →+* F) (v : Fin 31 → R) (L z x t : R) :
    φ (leading v L z x t)=leading (φ ∘ v) (φ L) (φ z) (φ x) (φ t) := by
  simp [leading,map_ofNat]

theorem tail_map (φ : R →+* F) (v : Fin 31 → R) (L z x t : R) :
    φ (tail v L z x t)=tail (φ ∘ v) (φ L) (φ z) (φ x) (φ t) := by
  simp [tail,map_ofNat]

variable {K E : Type} [Field K] [CharZero K] [Field E] [CharZero E]
    {A : ValuationSubring K} {φ : E →+* ResidueField A}
    {v : Fin 31 → K} {y : Fin 31 → E} {L a b μ : K}

theorem leading_read (v : Fin 31 → K) (L a b : K) :
    leading v L (a*b) a (L*b)=(196608*(a))*firstPhi v L a b := by
  unfold leading firstPhi m27
  ring

theorem tail_read (v : Fin 31 → K) (L a b μ : K) :
    (196608*(a))*(μ*firstPsi v L a b)=(μ)*tail v L (a*b) a (L*b) := by
  unfold tail firstPsi m27
  ring

omit [CharZero K] in
theorem survives (h : Context A φ y v L a b) (u : E) :
    leading y 0 (-(m27 y)/120) u 0≠0 := by
  intro e
  unfold leading at e
  apply first_tied h.ind h.odd u
  unfold eq4 first4 linear4 linear2 full26 m27
  unfold m27 at e
  linear_combination 5*e/8192

theorem compare (h : Context A φ y v L a b) (ha : A.valuation a≤1) (k : A.valuation (L*b)<1)
    (sm : A.valuation (μ)<1) :
    A.valuation (μ*firstPsi v L a b)<A.valuation (firstPhi v L a b) := by
  choose V up down using (show ∀ i, ∃ r : A, A.subtype r=v i ∧ residue A r=φ (y i) from h.labels)
  obtain ⟨s,ls,rs⟩ := vanishing (φ:=φ) h.small
  obtain ⟨z,lz,rz⟩ := h.mixed
  obtain ⟨u,x,lx,rx⟩ := h.physical ha
  obtain ⟨t,lt,rt⟩ := vanishing (φ:=φ) k
  have up' : A.subtype ∘ V=v := funext up
  have down' : residue A ∘ V=φ ∘ y := funext down
  refine key (φ:=φ) (c:=196608*(a)) sm ?_ (survives h u) ?_
  swap
  · exact ⟨tail V s z x t,by rw [tail_map,up',ls,lz,lx,lt];exact tail_read v L a b μ⟩
  refine ⟨leading V s z x t,?_,?_⟩
  · rw [leading_map,up',ls,lz,lx,lt]
    exact leading_read v L a b
  rw [leading_map,down',rs,rz,rx,rt,leading_map φ]

#print axioms leading_read
#print axioms tail_read
#print axioms survives
#print axioms compare
end FirstSmall
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Label
