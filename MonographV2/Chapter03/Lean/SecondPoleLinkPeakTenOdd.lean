import SecondPoleLinkPrime
import FirstPeakDiscriminant
import SecondOriginalTerminalPrime
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import FirstPeakTenthSigns
import FirstPeakOddDirection31

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakNumbers1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakNumbers2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakNumbers3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakNumbers4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakNumbers5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakNumbers6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakNumbers7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakNumbers8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakNumbers9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


open IsLocalRing MultiplicationBudget.BReflection.GeometricMass
open MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Tail


theorem second_ten_odd_labels (q : SecondActualPrime) (hf : Odd (secondInertia q)) :
    AlgebraicIndependent ℚ (secondY q) ∧
    Odd (Module.finrank ↥(IntermediateField.adjoin ℚ (Set.range (secondY q))) (secondK q)) := by
  obtain ⟨hy,e⟩ := physicalLabels_degree (A:=C₂) (secondIdeal q)
  change secondInertia q=Module.finrank ↥(generated (secondY q)) (secondK q) at e
  rw [e] at hf
  exact ⟨hy,hf⟩

theorem second_peak_no30 (q : SecondActualPrime) (hf : Odd (secondInertia q)) (d : secondK q) :
    d^2≠30 := by
  intro e
  obtain ⟨hy,odd⟩ := second_ten_odd_labels q hf
  let sys : Unit → MvPolynomial Unit ℚ := fun _ => MvPolynomial.X ()^2-30
  let x : Unit → secondK q := fun _ => d
  have hx : ∀ j, MvPolynomial.aeval x (sys j)=0 := by
    intro j
    simp only [sys,map_sub,map_pow,map_ofNat,MvPolynomial.aeval_X,x]
    linear_combination e
  obtain ⟨p,hp,hd,z,hz,_⟩ := specialize_independent_labels (secondY q) hy odd sys
    (fun _ : Empty => 0) x hx (fun i => i.elim)
  let _ : Fact (Irreducible p) := ⟨hp⟩
  let _ : FiniteDimensional ℚ (AdjoinRoot p) := .of_finrank_pos hd.pos
  have r := hz ()
  simp only [sys,map_sub,map_pow,map_ofNat,MvPolynomial.aeval_X,sub_eq_zero] at r
  have s : IsSquare (algebraMap ℚ (AdjoinRoot p) (30:ℚ)) := by
    refine ⟨z (),?_⟩
    rw [map_ofNat,←sq,r]
  have n := square_descends_odd_extension ℚ (AdjoinRoot p) hd _ s
  have m : IsSquare (30:ℕ) := Rat.isSquare_natCast_iff.mp (by simpa only [Nat.cast_ofNat] using n)
  obtain ⟨u,hu⟩ := m
  rcases (show u≤5 ∨ 6≤u by omega) with lo|hi
  · have k := Nat.mul_le_mul lo lo
    omega
  have k := Nat.mul_le_mul hi hi
  omega


#print axioms second_ten_odd_labels
#print axioms second_peak_no30

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakTenSigns1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakTenSigns2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakTenSigns3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakTenSigns4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakTenSigns5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakTenSigns6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakTenSigns7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakTenSigns8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakTenSigns9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


open IsLocalRing MultiplicationBudget.BReflection.GeometricMass
open MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Tail


/-- The valuation ring in the original field is precisely the local ring
used in the inertia computation. No geometric field extension is involved. -/
def secondTenRing (q : SecondActualPrime) :
    secondDVR q ≃+* (secondV q).valuationSubring := by
  let v := secondV q
  let i : secondDVR q →+* PencilSource := primeToField (secondIdeal q)
  let b : secondDVR q →+* v.valuationSubring :=
    i.codRestrict v.valuationSubring (fun a=>(second_scalar_local_iff q _).mp ⟨a,rfl⟩)
  apply RingEquiv.ofBijective b
  constructor
  · intro a b h
    exact primeToField_injective (secondIdeal q) (congrArg Subtype.val h)
  intro x
  obtain ⟨a,ha⟩ := (second_scalar_local_iff q x).mpr x.property
  exact ⟨a,Subtype.ext ha⟩

def secondTenK (q : SecondActualPrime) :
    secondK q ≃+* ResidueField (secondV q).valuationSubring :=
  ResidueField.mapEquiv (secondTenRing q)

theorem second_ten_norm (q : SecondActualPrime) (hf : Odd (secondInertia q)) (a b : secondK q)
    (n : ℕ) (hn : 0<n) : a^2+3*b^2+n≠0 := by
  intro e
  obtain ⟨hy,h⟩ := second_ten_odd_labels q hf
  let f : Unit → MvPolynomial (Fin 2) ℚ := fun _ =>
    (MvPolynomial.X (0:Fin 2):MvPolynomial (Fin 2) ℚ)^2+3*MvPolynomial.X 1^2+(n:MvPolynomial (Fin 2) ℚ)
  have fx : ∀ i, MvPolynomial.aeval ![a,b] (f i)=0 := by
    intro i
    simp only [f,map_add,map_mul,map_natCast,map_ofNat,map_pow,MvPolynomial.aeval_X]
    exact e
  obtain ⟨p,hp,o,x,hx,_⟩ := specialize_independent_labels (secondY q) hy h f
    (fun _ : Empty => 0) ![a,b] fx (fun i => i.elim)
  let _ : Fact (Irreducible p) := ⟨hp⟩
  let _ : FiniteDimensional ℚ (AdjoinRoot p) := .of_finrank_pos o.pos
  let _ : CharZero (AdjoinRoot p) := charZero_of_injective_algebraMap
    (algebraMap ℚ (AdjoinRoot p)).injective
  apply Tenth.oddNorm o (x 0) (x 1) n hn
  simpa only [f,map_add,map_mul,map_natCast,map_ofNat,map_pow,MvPolynomial.aeval_X] using hx ()

theorem second_ten_signs (q : SecondActualPrime) (hf : Odd (secondInertia q)) (d x : secondK q) : Tenth.Signs d x := by
  constructor
  · intro e
    apply second_ten_norm q hf (15*d-5) 0 210 (by decide)
    norm_num
    linear_combination 5*e
  constructor
  · intro e
    apply second_ten_norm q hf (30*d-3) 0 231 (by decide)
    norm_num
    linear_combination 60*e
  intro e
  apply second_ten_norm q hf (5*x) (10*d+5*x-1) 77 (by decide)
  norm_num
  linear_combination 10*e

theorem second_ten_all_signs (q : SecondActualPrime) (hf : Odd (secondInertia q))
    (d x : ResidueField (secondV q).valuationSubring) : Tenth.Signs d x := by
  let k := (secondTenK q).symm.toRingHom
  obtain ⟨a,b,c⟩ := second_ten_signs q hf (k d) (k x)
  unfold Tenth.Signs
  refine ⟨?_,?_,?_⟩
  · intro h
    apply a
    simpa only [map_add,map_mul,map_sub,map_pow,map_ofNat,map_zero] using congrArg k h
  · intro h
    apply b
    simpa only [map_add,map_mul,map_sub,map_pow,map_ofNat,map_zero] using congrArg k h
  intro h
  apply c
  simpa only [map_add,map_mul,map_sub,map_pow,map_ofNat,map_zero] using congrArg k h

#print axioms secondTenRing
#print axioms secondTenK
#print axioms second_ten_norm
#print axioms second_ten_signs
#print axioms second_ten_all_signs

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakTenOdd1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakTenOdd2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakTenOdd3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakTenOdd4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakTenOdd5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakTenOdd6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakTenOdd7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakTenOdd8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakTenOdd9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


open IsLocalRing MultiplicationBudget.BReflection.GeometricMass
open MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Tail
open MF25.ReflectionSixthPacket.Source


open MultiplicationBudget.BReflection.GeometricMass.Peak.Tenth

theorem second_ten_odd_direction (q : SecondActualPrime) (hf : Odd (secondInertia q))
    (h : leadingPoint (secondK q)) : At31 leadingPoint := by
  obtain ⟨y,w,t,ha,hz⟩ := h
  let z := coordinates y w
  have e : ∀ i, MvPolynomial.aeval z (equations31 i)=0 := (equations31_iff z).mpr ⟨ha,t⟩
  obtain ⟨j,hj,hz'⟩ : ∃ j : Slots31, (j=none ∨ j=some 1 ∨ j=some 4) ∧ z j≠0 := by
    rcases hz with s|s|s
    · exact ⟨none,.inl rfl,s⟩
    · exact ⟨some 1,.inr (.inl rfl),s⟩
    exact ⟨some 4,.inr (.inr rfl),s⟩
  have g : ∀ _ : Unit, MvPolynomial.aeval z (MvPolynomial.X j : Labels31)≠0 := by
    intro _
    rwa [MvPolynomial.aeval_X]
  obtain ⟨hy,ho⟩ := second_ten_odd_labels q hf
  obtain ⟨p,hp,hd,x,hx,hg⟩ := specialize_independent_labels (secondY q) hy ho equations31
    (fun _ : Unit => MvPolynomial.X j) z e g
  let _ : Fact (Irreducible p) := ⟨hp⟩
  let _ : FiniteDimensional ℚ (AdjoinRoot p) := .of_finrank_pos hd.pos
  let _ : CharZero (AdjoinRoot p) := charZero_of_injective_algebraMap
    (algebraMap ℚ (AdjoinRoot p)).injective
  have hq : x j≠0 := by simpa only [MvPolynomial.aeval_X] using hg ()
  obtain ⟨b,r⟩ := (equations31_iff x).mp hx
  apply locate31 (AdjoinRoot p) hd
  refine ⟨x none,FreeRows.input (x ∘ some),r,b,?_⟩
  rcases hj with rfl|rfl|rfl
  · exact .inl hq
  · exact .inr (.inl hq)
  exact .inr (.inr hq)

theorem second_ten_transport {E F : Type} [Field E] [Field F] [CharZero E] [CharZero F]
    (e : E ≃+* F) (h : leadingPoint F) : leadingPoint E := by
  obtain ⟨u,w,t,a,b⟩ := h
  let m := rat e.symm.toRingHom
  let n := rat e.toRingHom
  have hmn (x : F) : n (m x)=x := e.apply_symm_apply x
  have hw : mapInput n (mapInput m w)=w := by
    simp only [mapInput,hmn]
  refine ⟨m u,mapInput m w,?_,?_,?_⟩
  · apply Tenth.pullback e.toRingHom
    change Tenth.Witness (n (m u)) (mapInput n (mapInput m w))
    rw [hmn,hw]
    exact t
  · change m w.a=1
    rw [a,map_one]
  change m u≠0 ∨ m w.b≠0 ∨ m w.g≠0
  exact b.imp ((_root_.map_ne_zero m).mpr) (Or.imp ((_root_.map_ne_zero m).mpr)
      ((_root_.map_ne_zero m).mpr))

theorem second_ten_locate (q : SecondActualPrime) (ho : Odd (secondInertia q))
    [CharZero (ResidueField (secondV q).valuationSubring)]
    (h : leadingPoint (ResidueField (secondV q).valuationSubring)) : At31 leadingPoint :=
  second_ten_odd_direction q ho (second_ten_transport (secondTenK q) h)

#print axioms second_ten_odd_direction
#print axioms second_ten_transport
#print axioms second_ten_locate

end
end MultiplicationBudget.BReflection.Semilinear
