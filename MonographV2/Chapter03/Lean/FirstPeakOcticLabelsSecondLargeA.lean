import FirstPeakOcticLabelsContext
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp

/-! Denominator-cleared chart 4 of the two label tests. Both identities keep the original independent label 19. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Label
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 56000

namespace SecondLarge
open IsLocalRing
variable {R F : Type} [CommRing R] [Field F]

def leading (v : Fin 31 → R) (L z x t : R) :=
    -196608*(v 25)+98304*(v 23)*x+172032*(v 28)*(v 29)+294912*L*t*(v 27)
    +19660800*L*t*z+8847360*(v 28)*x*z-73728*(v 25)*x*(v 30)-73728*(v 26)*(v 29)*x
    +491520*t^2*(v 29)+221184*L^2*(v 27)*(v 30)+7372800*L^2*(v 30)*z-258048*L*t*(v 29)*(v 30)
    +64512*(v 28)*(v 29)*x*(v 30)-196608*(v 26)*x^2*z-204288*L^2*(v 29)*(v 30)^2+172032*(v 28)*x^2*(v 30)*z
    +41472*L^2*(v 27)*x*(v 30)^2-2764800*L^2*x*(v 30)^2*z-38976*L^2*(v 29)*x*(v 30)^3-53760*L^2*x^2*(v 30)^3*z

def tail (v : Fin 31 → R) (L z x t : R) :=
    196608*(v 21)+196608*(v 19)*x-147456*(v 24)*(v 29)-131072*(v 24)*(v 27)*x
    -393216*(v 24)*x*z-196608*(v 23)*(v 28)*x-122880*(v 22)*(v 29)*x-122880*(v 21)*x*(v 30)
    -131072*(v 25)*(v 26)*x-65536*(v 25)*t^2-196608*L^2*(v 23)*(v 30)-131072*L^2*(v 26)*(v 27)
    +589824*L^2*(v 26)*z-196608*L*(v 28)*t*(v 27)-13762560*L*(v 28)*t*z+122880*L*(v 25)*t*(v 30)
    +24576*L*(v 26)*t*(v 29)+206848*(v 24)*(v 29)*x*(v 30)+196608*(v 22)*x^2*z+131072*(v 28)^2*(v 27)*x
    -3145728*(v 28)^2*x*z+262144*(v 28)*(v 25)*x*(v 30)+262144*(v 28)*(v 26)*(v 29)*x-311296*(v 28)*t^2*(v 29)
    +114688*L^2*(v 28)*(v 27)*(v 30)-6045696*L^2*(v 28)*(v 30)*z+119808*L^2*(v 25)*(v 30)^2+280576*L^2*(v 26)*(v 29)*(v 30)
    +43008*L*(v 28)*t*(v 29)*(v 30)+131072*L*t^3*(v 27)+2359296*L*t^3*z-147456*(v 24)*x^2*(v 30)*z
    -344064*(v 28)^2*(v 29)*x*(v 30)-98304*t^4*(v 29)+122880*L^2*(v 23)*x*(v 30)^2-213248*L^2*(v 28)*(v 29)*(v 30)^2
    +212992*L^2*(v 26)*(v 27)*x*(v 30)+442368*L^2*(v 26)*x*(v 30)*z-131072*L^2*t^2*(v 27)*(v 30)-12288000*L^2*t^2*(v 30)*z
    -421888*L*t^3*(v 29)*(v 30)-61440*L^3*t*(v 27)*(v 30)^2+1843200*L^3*t*(v 30)^2*z-322560*L^2*(v 28)*(v 27)*x*(v 30)^2
    +1665024*L^2*(v 28)*x*(v 30)^2*z-106880*L^2*(v 25)*x*(v 30)^3-291456*L^2*(v 26)*(v 29)*x*(v 30)^2+226304*L^2*t^2*(v 29)*(v 30)^2
    -94208*L^4*(v 27)*(v 30)^3+1889280*L^4*(v 30)^3*z+67200*L^3*t*(v 29)*(v 30)^3+389088*L^2*(v 28)*(v 29)*x*(v 30)^3
    +82944*L^2*(v 26)*x^2*(v 30)^2*z+88648*L^4*(v 29)*(v 30)^4-37632*L^2*(v 28)*x^2*(v 30)^3*z+94880*L^4*(v 27)*x*(v 30)^4
    -219840*L^4*x*(v 30)^4*z-87731*L^4*(v 29)*x*(v 30)^5+9576*L^4*x^2*(v 30)^5*z

theorem leading_map (φ : R →+* F) (v : Fin 31 → R) (L z x t : R) :
    φ (leading v L z x t)=leading (φ ∘ v) (φ L) (φ z) (φ x) (φ t) := by
  simp [leading,map_ofNat]

theorem tail_map (φ : R →+* F) (v : Fin 31 → R) (L z x t : R) :
    φ (tail v L z x t)=tail (φ ∘ v) (φ L) (φ z) (φ x) (φ t) := by
  simp [tail,map_ofNat]

variable {K E : Type} [Field K] [CharZero K] [Field E] [CharZero E]
    {A : ValuationSubring K} {φ : E →+* ResidueField A}
    {v : Fin 31 → K} {y : Fin 31 → E} {L a b μ : K}

theorem leading_read (v : Fin 31 → K) (L a b : K) (na : a≠0) :
    leading v L (a*b) a⁻¹ (L*a)=(196608*(a⁻¹))*secondPhi v L a b := by
  unfold leading secondPhi m27
  field_simp
  ring

theorem tail_read (v : Fin 31 → K) (L a b μ : K) (na : a≠0) :
    (196608*(a⁻¹))*(μ*secondPsi v L a b)=(μ)*tail v L (a*b) a⁻¹ (L*a) := by
  unfold tail secondPsi m27
  field_simp
  ring

omit [CharZero K] in
theorem survives (h : Context A φ y v L a b) :
    leading y 0 (-(m27 y)/120) 0 0≠0 := by
  intro e
  unfold leading at e
  apply (nonzero h.ind).2.2.2.1
  unfold short25
  linear_combination -e/196608

theorem compare (h : Context A φ y v L a b) (ha : 1<A.valuation a) (k : A.valuation (L*a)<1)
    (sm : A.valuation (μ)<1) :
    A.valuation (μ*secondPsi v L a b)<A.valuation (secondPhi v L a b) := by
  choose V up down using (show ∀ i, ∃ r : A, A.subtype r=v i ∧ residue A r=φ (y i) from h.labels)
  obtain ⟨s,ls,rs⟩ := vanishing (φ:=φ) h.small
  obtain ⟨z,lz,rz⟩ := h.mixed
  have na := A.valuation.pos_iff.mp (zero_lt_one.trans ha)
  have hs : A.valuation a⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ ha
  obtain ⟨x,lx,rx⟩ := vanishing (φ:=φ) hs
  obtain ⟨t,lt,rt⟩ := vanishing (φ:=φ) k
  have up' : A.subtype ∘ V=v := funext up
  have down' : residue A ∘ V=φ ∘ y := funext down
  refine key (φ:=φ) (c:=196608*(a⁻¹)) sm ?_ (survives h) ?_
  swap
  · exact ⟨tail V s z x t,by rw [tail_map,up',ls,lz,lx,lt];exact tail_read v L a b μ na⟩
  refine ⟨leading V s z x t,?_,?_⟩
  · rw [leading_map,up',ls,lz,lx,lt]
    exact leading_read v L a b na
  rw [leading_map,down',rs,rz,rx,rt,leading_map φ]

#print axioms leading_read
#print axioms tail_read
#print axioms survives
#print axioms compare
end SecondLarge
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Label

/-! Denominator-cleared chart 6 of the two label tests. Both identities keep the original independent label 19. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Label
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 56000

namespace SecondLargeA
open IsLocalRing
variable {R F : Type} [CommRing R] [Field F]

def leading (v : Fin 31 → R) (L z x t : R) :=
    491520*(v 29)+294912*L*t*(v 27)+19660800*L*t*z-196608*(v 25)*t^2
    -258048*L*t*(v 29)*(v 30)+98304*(v 23)*t^2*x+172032*(v 28)*t^2*(v 29)+8847360*(v 28)*t^2*x*z
    -73728*(v 25)*t^2*x*(v 30)-73728*(v 26)*t^2*(v 29)*x+221184*L^2*t^2*(v 27)*(v 30)+7372800*L^2*t^2*(v 30)*z
    +64512*(v 28)*t^2*(v 29)*x*(v 30)-196608*(v 26)*t^2*x^2*z-204288*L^2*t^2*(v 29)*(v 30)^2+172032*(v 28)*t^2*x^2*(v 30)*z
    +41472*L^2*t^2*(v 27)*x*(v 30)^2-2764800*L^2*t^2*x*(v 30)^2*z-38976*L^2*t^2*(v 29)*x*(v 30)^3-53760*L^2*t^2*x^2*(v 30)^3*z

def tail (v : Fin 31 → R) (L z x t : R) :=
    -98304*(v 29)+131072*L*t*(v 27)+2359296*L*t*z-65536*(v 25)*t^2
    -421888*L*t*(v 29)*(v 30)-311296*(v 28)*t^2*(v 29)+196608*(v 21)*t^4-131072*L^2*t^2*(v 27)*(v 30)
    -12288000*L^2*t^2*(v 30)*z-196608*L*(v 28)*t^3*(v 27)-13762560*L*(v 28)*t^3*z+122880*L*(v 25)*t^3*(v 30)
    +24576*L*(v 26)*t^3*(v 29)+196608*(v 19)*t^4*x-147456*(v 24)*t^4*(v 29)+226304*L^2*t^2*(v 29)*(v 30)^2
    +43008*L*(v 28)*t^3*(v 29)*(v 30)-131072*(v 24)*t^4*(v 27)*x-393216*(v 24)*t^4*x*z-196608*(v 23)*(v 28)*t^4*x
    -122880*(v 22)*t^4*(v 29)*x-122880*(v 21)*t^4*x*(v 30)-131072*(v 25)*(v 26)*t^4*x-196608*L^2*(v 23)*t^4*(v 30)
    -131072*L^2*(v 26)*t^4*(v 27)+589824*L^2*(v 26)*t^4*z+206848*(v 24)*t^4*(v 29)*x*(v 30)+196608*(v 22)*t^4*x^2*z
    +131072*(v 28)^2*t^4*(v 27)*x-3145728*(v 28)^2*t^4*x*z+262144*(v 28)*(v 25)*t^4*x*(v 30)+262144*(v 28)*(v 26)*t^4*(v 29)*x
    -61440*L^3*t^3*(v 27)*(v 30)^2+1843200*L^3*t^3*(v 30)^2*z+114688*L^2*(v 28)*t^4*(v 27)*(v 30)-6045696*L^2*(v 28)*t^4*(v 30)*z
    +119808*L^2*(v 25)*t^4*(v 30)^2+280576*L^2*(v 26)*t^4*(v 29)*(v 30)-147456*(v 24)*t^4*x^2*(v 30)*z-344064*(v 28)^2*t^4*(v 29)*x*(v 30)
    +67200*L^3*t^3*(v 29)*(v 30)^3+122880*L^2*(v 23)*t^4*x*(v 30)^2-213248*L^2*(v 28)*t^4*(v 29)*(v 30)^2+212992*L^2*(v 26)*t^4*(v 27)*x*(v 30)
    +442368*L^2*(v 26)*t^4*x*(v 30)*z-322560*L^2*(v 28)*t^4*(v 27)*x*(v 30)^2+1665024*L^2*(v 28)*t^4*x*(v 30)^2*z-106880*L^2*(v 25)*t^4*x*(v 30)^3
    -291456*L^2*(v 26)*t^4*(v 29)*x*(v 30)^2-94208*L^4*t^4*(v 27)*(v 30)^3+1889280*L^4*t^4*(v 30)^3*z+389088*L^2*(v 28)*t^4*(v 29)*x*(v 30)^3
    +82944*L^2*(v 26)*t^4*x^2*(v 30)^2*z+88648*L^4*t^4*(v 29)*(v 30)^4-37632*L^2*(v 28)*t^4*x^2*(v 30)^3*z+94880*L^4*t^4*(v 27)*x*(v 30)^4
    -219840*L^4*t^4*x*(v 30)^4*z-87731*L^4*t^4*(v 29)*x*(v 30)^5+9576*L^4*t^4*x^2*(v 30)^5*z

theorem leading_map (φ : R →+* F) (v : Fin 31 → R) (L z x t : R) :
    φ (leading v L z x t)=leading (φ ∘ v) (φ L) (φ z) (φ x) (φ t) := by
  simp [leading,map_ofNat]

theorem tail_map (φ : R →+* F) (v : Fin 31 → R) (L z x t : R) :
    φ (tail v L z x t)=tail (φ ∘ v) (φ L) (φ z) (φ x) (φ t) := by
  simp [tail,map_ofNat]

variable {K E : Type} [Field K] [CharZero K] [Field E] [CharZero E]
    {A : ValuationSubring K} {φ : E →+* ResidueField A}
    {v : Fin 31 → K} {y : Fin 31 → E} {L a b μ : K}

theorem leading_read (v : Fin 31 → K) (L a b : K) (na : a≠0) (nl : L≠0) :
    leading v L (a*b) a⁻¹ (L*a)⁻¹=(196608*(a⁻¹*((L*a)⁻¹)^2))*secondPhi v L a b := by
  unfold leading secondPhi m27
  field_simp
  ring

theorem tail_read (v : Fin 31 → K) (L a b μ : K) (na : a≠0) (nl : L≠0) :
    (196608*(a⁻¹*((L*a)⁻¹)^2))*(μ*secondPsi v L a b)=(μ*(L*a)^2)*tail v L (a*b) a⁻¹ (L*a)⁻¹ := by
  unfold tail secondPsi m27
  field_simp
  ring

omit [CharZero K] in
theorem survives (h : Context A φ y v L a b) :
    leading y 0 (-(m27 y)/120) 0 0≠0 := by
  intro e
  unfold leading at e
  apply (nonzero h.ind).2.2.2.2
  linear_combination e/491520

theorem compare (h : Context A φ y v L a b) (ha : 1<A.valuation a) (k : 1<A.valuation (L*a))
    (sm : A.valuation (μ*(L*a)^2)<1) :
    A.valuation (μ*secondPsi v L a b)<A.valuation (secondPhi v L a b) := by
  choose V up down using (show ∀ i, ∃ r : A, A.subtype r=v i ∧ residue A r=φ (y i) from h.labels)
  obtain ⟨s,ls,rs⟩ := vanishing (φ:=φ) h.small
  obtain ⟨z,lz,rz⟩ := h.mixed
  have na := A.valuation.pos_iff.mp (zero_lt_one.trans ha)
  have hs : A.valuation a⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ ha
  obtain ⟨x,lx,rx⟩ := vanishing (φ:=φ) hs
  have nk := A.valuation.pos_iff.mp (zero_lt_one.trans k)
  have nl := left_ne_zero_of_mul nk
  have kt : A.valuation (L*a)⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ k
  obtain ⟨t,lt,rt⟩ := vanishing (φ:=φ) kt
  have up' : A.subtype ∘ V=v := funext up
  have down' : residue A ∘ V=φ ∘ y := funext down
  refine key (φ:=φ) (c:=196608*(a⁻¹*((L*a)⁻¹)^2)) sm ?_ (survives h) ?_
  swap
  · exact ⟨tail V s z x t,by rw [tail_map,up',ls,lz,lx,lt];exact tail_read v L a b μ na nl⟩
  refine ⟨leading V s z x t,?_,?_⟩
  · rw [leading_map,up',ls,lz,lx,lt]
    exact leading_read v L a b na nl
  rw [leading_map,down',rs,rz,rx,rt,leading_map φ]

#print axioms leading_read
#print axioms tail_read
#print axioms survives
#print axioms compare
end SecondLargeA
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Label
