import FirstPoleOdd
import FirstPoleRed
import SecondOriginalTerminalPrime

/-! Residues from the actual odd place. The geometric residue field
can be larger. We descend any integral element of the original field
to the residue field whose relative degree is known to be odd. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial Semilinear StagesB MF25.BGenericSquare PencilTwist IsLocalRing
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 34000

local instance : Algebra PencilField PencilSource := pencilAlgebra familyOne familyOne_injective
local instance : Algebra PencilBase PencilSource := pencilBaseAlgebra familyOne familyOne_injective
local instance : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyOne familyOne_injective
local instance : Module.Finite PencilField PencilSource := actualPencilFinite familyOne familyOne_injective
local instance : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance : Module.IsTorsionFree PencilBase PencilSource := .trans_faithfulSMul PencilBase PencilField PencilSource

open scoped Classical
local notation "C₁" => FirstOriginalIntegral
local instance : IsDedekindDomain C₁ := IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₁
local instance : IsFractionRing C₁ PencilSource := integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


abbrev peakIdeal (q : FirstPlaces) := (actualFirstHeightOne q).asIdeal
scoped instance (q : FirstPlaces) : (peakIdeal q).IsMaximal :=
  q.property.1.isMaximal (actualFirst_ne_bot q)
scoped instance (q : FirstPlaces) : (peakIdeal q).LiesOver (origin (L 31)) := by
  rw [origin_span]
  exact q.property.2

abbrev peakDVR (q : FirstPlaces) := Localization.AtPrime (peakIdeal q)
scoped instance peakDVRRing (q : FirstPlaces) : CommRing (peakDVR q) :=
  OreLocalization.instCommRing (R:=C₁) (S:=(peakIdeal q).primeCompl)
scoped instance peakDVRLocal (q : FirstPlaces) : IsLocalRing (peakDVR q) :=
  Localization.AtPrime.isLocalRing (R:=C₁) (P:=peakIdeal q)
abbrev peakK (q : FirstPlaces) := IsLocalRing.ResidueField (peakDVR q)

scoped instance (q : FirstPlaces) : CharZero (peakK q) := by
  let i := (IsLocalRing.residue (peakDVR q)).comp (ground (F := L 31) (peakIdeal q))
  let _ := i.toAlgebra
  exact charZero_of_injective_algebraMap (algebraMap (L 31) (peakK q)).injective

abbrev peakY (q : FirstPlaces) : Fin 31 → peakK q :=
  physicalLabels (A:=C₁) (peakIdeal q)


theorem odd_labels (q : FirstPlaces) (hf : Odd (firstInertia q)) :
    AlgebraicIndependent ℚ (peakY q) ∧
    Odd (Module.finrank ↥(IntermediateField.adjoin ℚ (Set.range (peakY q))) (peakK q)) := by
  obtain ⟨hy,e⟩ := physicalLabels_degree (A:=C₁) (peakIdeal q)
  change firstInertia q = Module.finrank ↥(generated (peakY q)) (peakK q) at e
  rw [e] at hf
  exact ⟨hy,hf⟩

variable {K : Type} [Field K] [Algebra PencilField K]
    {A : ValuationSubring K} {q : FirstPlaces} {σ : FirstEmb K}

def residueLift (hs : supports A.valuation q σ) : peakDVR q →+* A :=
  let f := (firstMap σ).comp (primeToField (peakIdeal q))
  f.codRestrict A (fun z => A.mem_of_valuation_le_one _
    ((hs _).mpr ⟨z,rfl⟩))

theorem lift_value (hs : supports A.valuation q σ) (z : peakDVR q) :
    ((residueLift hs z : A):K)=σ (primeToField (peakIdeal q) z) := rfl

theorem lift_local (hs : supports A.valuation q σ) :
    IsLocalHom ((residue A).comp (residueLift hs)) := by
  constructor
  intro z hz
  let r := primeToField (peakIdeal q)
  have one : 1≤A.valuation (σ (r z)) := by
    by_contra! m
    apply hz.ne_zero
    change residue A (residueLift hs z)=0
    rw [residue_eq_zero_iff,A.valuation_lt_one_iff,lift_value]
    exact m
  have nz : r z≠0 := by
    intro he
    rw [he,map_zero,map_zero] at one
    exact (not_lt_of_ge one) zero_lt_one
  have e : A.valuation (σ ((r z)⁻¹))≤1 := by
    rw [map_inv₀,map_inv₀]
    exact inv_le_one_of_one_le₀ one
  have reg : regular (peakIdeal q) (r z)⁻¹ := (hs _).mp e
  obtain ⟨y,hy⟩ := reg
  have he : z*y=1 := by
    apply primeToField_injective (peakIdeal q)
    change r (z*y)=r 1
    rw [map_mul,map_one,show r y=(r z)⁻¹ from hy,mul_inv_cancel₀ nz]
  exact ⟨⟨z,y,he,(mul_comm _ _).trans he⟩,rfl⟩

def restrictResidue (hs : supports A.valuation q σ) : peakK q →+* ResidueField A :=
  let _ := lift_local hs
  ResidueField.lift ((residue A).comp (residueLift hs))

theorem captures (hs : supports A.valuation q σ)
    (z : PencilSource) (hz : A.valuation (σ z)≤1) :
    ∃ y : peakK q, restrictResidue hs y=Tail.red A (σ z) := by
  obtain ⟨t,rfl⟩ := (hs _).mp hz
  exact ⟨residue (peakDVR q) t,(Tail.red_of (residueLift hs t)).symm⟩

#print axioms odd_labels
#print axioms lift_value
#print axioms lift_local
#print axioms captures
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
