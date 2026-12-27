import SecondPoleLinkPeakEightPoleMiddle
import SecondPoleLinkPeakEightAlpha
import SecondPoleLinkShiftReduce

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakDeepFace1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakDeepFace2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakDeepFace3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakDeepFace4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakDeepFace5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakDeepFace6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakDeepFace7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakDeepFace8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakDeepFace9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R

open IsLocalRing SecondWide
variable {q : SecondActualPrime} {d : OcticFrame q} {σ : PencilSource}
local notation "Z" => secondOriginalEvenRow
local notation "Y₀" => secondOriginalOddRow
local notation "ι" => primeToField (secondIdeal q)
local notation "ρ" => residue (secondDVR q)
local notation "ν" => secondV q
local notation "μ" => secondOriginalEvenRow.d⁻¹
open SecondPole.Sector


theorem DispRed.fromDVR {x : PencilSource} {y : secondDVR q} (e : ι y=x) : DispRed q x (ρ y) := by
  rw [←e]
  exact ⟨(second_scalar_local_iff q _).mp ⟨_,rfl⟩,take_from ι (primeToField_injective (secondIdeal q)) y⟩

theorem DispRed.near {x : PencilSource} {y : secondDVR q} (e : ν (x-ι y)<1) : DispRed q x (ρ y) := by
  exact ((DispRed.small e).add (DispRed.fromDVR (q:=q) (y:=y) rfl)).via
    (by rw [sub_add_cancel]) (zero_add _)

theorem DispRed.neg {x : PencilSource} {y : secondK q} (h : DispRed q x y) :
    DispRed q (-x) (-y) := by
  have z : DispRed q 0 0 := DispRed.small (by rw [map_zero];exact zero_lt_one)
  simpa only [zero_sub] using z.sub h

theorem DispRed.digit (q : SecondActualPrime) (n : ℕ) [n.AtLeastTwo] :
    DispRed q (OfNat.ofNat n) (OfNat.ofNat n) := by
  exact DispRed.num q n

theorem DispRed.approx {x y : PencilSource} {b : secondK q} (h : DispRed q y b)
    (e : ν (x-y)<1) : DispRed q x b :=
  ((DispRed.small e).add h).via (by rw [sub_add_cancel]) (zero_add _)

#print axioms DispRed.fromDVR
#print axioms DispRed.near
#print axioms DispRed.neg
#print axioms DispRed.digit
#print axioms DispRed.approx

def OcticFrame.DeepFace (d : OcticFrame q) : Prop :=
  let a := d.even
  let b := d.odd
  a 0≠0 ∧ b 0≠0 ∧ a 1=0 ∧ b 1=0 ∧ a 2=0 ∧ b 2=0 ∧ a 3=0 ∧
    b 3=0 ∧ b 4=0 ∧ b 5= -120*a 0*b 0 ∧ b 6=0

theorem OcticFrame.Valid.deep_face (h : d.Valid μ μ)
    (ho : Odd (secondInertia q))
    (eq : PoleSystem (Sector.Point.map ρ (d.point 1 1 1)) 0 1 0) : d.DeepFace := by
  rcases h.orient ho with ⟨p,q0,ax,_⟩|⟨l,ax,_⟩
  · have y := eq.original p q0 (map_one _)
    simp only [Sector.Point.map,OcticFrame.point,map_one] at y
    obtain ⟨b,a,f,g,r,s,e,_,z,n⟩ := y.deep_chart ax
    exact ⟨a,b,f,g,s,r,z,p,q0,n,e⟩
  have y := eq.exchange l (map_one _)
  simp only [Sector.Point.map,OcticFrame.point,map_one] at y
  obtain ⟨a,b,g,f,s,r,e,p,q0,n⟩ := y.deep_chart ax
  refine ⟨a,b,f,g,s,r,l,p,q0,?_,e⟩
  change ρ (d.b 5)= -120*ρ (d.a 0)*ρ (d.b 0)
  linear_combination n

def secondDeepPoint (q : SecondActualPrime) : Prop :=
  let z := secondOriginalEvenRow
  let v := secondV q
  v z.d^2<v z.t ∧ v z.t^2<v z.d*v z.c ∧
    ∃ d : OcticFrame q, d.Valid z.d⁻¹ z.d⁻¹ ∧ d.DeepFace

#print axioms OcticFrame.DeepFace
#print axioms OcticFrame.Valid.deep_face
#print axioms secondDeepPoint

end
end MultiplicationBudget.BReflection.Semilinear
