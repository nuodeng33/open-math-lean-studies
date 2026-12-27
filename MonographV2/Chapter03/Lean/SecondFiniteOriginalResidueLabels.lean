import SecondActualPrimeLocal
import BGenericSquare.Geometry
import Mathlib.RingTheory.Valuation.LocalSubring

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 2000
set_option synthInstance.maxHeartbeats 100000
set_option linter.style.haveILetI false

local instance : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance : Module.IsTorsionFree PencilBase PencilSource := .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance : IsDedekindDomain C₂ := IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance : IsFractionRing C₂ PencilSource := integralClosure.isFractionRing_of_finite_extension PencilField PencilSource

/-- The original second-pencilled residue is formed in the actual adic
valuation subring of the original function field, not a surrogate field. -/
abbrev SecondFiniteInteger (q : SecondActualPrime) :=
  ((actualSecondHeightOne q).valuation PencilSource).valuationSubring

abbrev SecondFiniteResidue (q : SecondActualPrime) :=
  IsLocalRing.ResidueField (SecondFiniteInteger q)

/-- Constants of the original rational coefficient field really are integral
at every prime of the second pencil. -/
def secondFiniteIntegralConstants (q : SecondActualPrime) :
    L 31 →+* SecondFiniteInteger q :=
  ((baseEmbedding familyTwo familyTwo_injective).comp Polynomial.C).codRestrict
    (SecondFiniteInteger q).toSubring
    (fun a => secondAdic_base_le_one q (C a))

/-- The residue map of the actual integral constants. Its source is the
unchanged original coefficient field with all 31 independent labels. -/
def secondFiniteResidueConstants (q : SecondActualPrime) :
    L 31 →+* SecondFiniteResidue q :=
  (IsLocalRing.residue (SecondFiniteInteger q)).comp (secondFiniteIntegralConstants q)

theorem secondFiniteResidueConstants_injective (q : SecondActualPrime) :
    Function.Injective (secondFiniteResidueConstants q) :=
  (secondFiniteResidueConstants q).injective

/-- A normalized target coefficient is the original integral constant
which labels that exact degree, before multiplying by the pencil parameter. -/
def secondFiniteTargetUnit (q : SecondActualPrime) (j : Fin 31) :
    SecondFiniteInteger q :=
  ⟨trueLabels familyTwo familyTwo_injective j,(secondAdic_trueLabels_unit q j).le⟩

theorem secondFiniteTargetUnit_constant (q : SecondActualPrime) (j : Fin 31) :
    secondFiniteTargetUnit q j=secondFiniteIntegralConstants q (vars 31 j) := by
  apply Subtype.ext
  change trueLabels familyTwo familyTwo_injective j =
    baseEmbedding familyTwo familyTwo_injective (C (vars 31 j))
  rfl

theorem secondFiniteTargetUnit_residue (q : SecondActualPrime) (j : Fin 31) :
    IsLocalRing.residue (SecondFiniteInteger q) (secondFiniteTargetUnit q j)=
      secondFiniteResidueConstants q (vars 31 j) := by
  rw [secondFiniteTargetUnit_constant]
  rfl

/-- Transport independent coordinates through the injection of the actual
rational coefficient field into its genuine adic residue. The rational
algebra on the residue is the actual composed map. -/
private theorem residue_constants_preserve_independent
    {A E : Type} [Field A] [Field E] [Algebra ℚ A]
    (g : A →+* E) {n : ℕ} (x : Fin n → A)
    (h : AlgebraicIndependent ℚ x) :
    letI : Algebra ℚ E := (g.comp (algebraMap ℚ A)).toAlgebra
    AlgebraicIndependent ℚ (g ∘ x) := by
  letI : Algebra ℚ E := (g.comp (algebraMap ℚ A)).toAlgebra
  let f : A →ₐ[ℚ] E := {toRingHom:=g,commutes':=fun _=>rfl}
  exact (AlgHom.algebraicIndependent_iff f g.injective).mpr h

/-- No genericity assumption on artificial residue parameters: all 31 original
labels in the genuine second residue are algebraically independent. -/
theorem secondFiniteResidueLabels_independent (q : SecondActualPrime) :
    letI : Algebra ℚ (SecondFiniteResidue q) :=
      ((secondFiniteResidueConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
    AlgebraicIndependent ℚ (secondFiniteResidueConstants q ∘ vars 31) := by
  have h : AlgebraicIndependent ℚ (vars 31) :=
    labels_independent (MvPolynomial.X : Fin 31 → P 31)
      (MvPolynomial.algebraicIndependent_X (Fin 31) ℚ)
  exact residue_constants_preserve_independent (secondFiniteResidueConstants q) (vars 31) h

#print axioms secondFiniteResidueConstants_injective
#print axioms secondFiniteTargetUnit_residue
#print axioms secondFiniteResidueLabels_independent
end
end MultiplicationBudget.BReflection.Semilinear
