import SecondActualDualRows
import ActualGoodPrime
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000

local instance : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance : Module.IsTorsionFree PencilBase PencilSource := .trans_faithfulSMul PencilBase PencilField PencilSource

abbrev SecondOriginalIntegral := integralClosure PencilBase PencilSource
abbrev SecondActualPrime := PencilPrimes familyTwo familyTwo_special
local notation "C₂" => SecondOriginalIntegral
local instance : IsDedekindDomain C₂ := IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance : IsFractionRing C₂ PencilSource := integralClosure.isFractionRing_of_finite_extension PencilField PencilSource

theorem actualSecond_ne_bot (q : SecondActualPrime) : q.val ≠ ⊥ := by
  let : q.val.IsPrime := q.property.1
  let : q.val.LiesOver (zeroPrime (L 31)) := q.property.2
  have hi : Function.Injective (algebraMap PencilBase C₂) := by
    intro a b he
    exact baseEmbedding_injective familyTwo familyTwo_injective (congrArg Subtype.val he)
  let : FaithfulSMul PencilBase C₂ := (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  exact Ideal.ne_bot_of_mem_primesOver (zeroPrime_ne_bot (L 31)) q.property

def actualSecondHeightOne (q : SecondActualPrime) : HeightOneSpectrum C₂ :=
  ⟨q.val,q.property.1,actualSecond_ne_bot q⟩

theorem secondAdic_base_le_one (q : SecondActualPrime) (a : PencilBase) :
    (actualSecondHeightOne q).valuation PencilSource (baseEmbedding familyTwo familyTwo_injective a) ≤ 1 :=
  (actualSecondHeightOne q).valuation_le_one (algebraMap PencilBase C₂ a)

theorem secondAdic_constant_unit (q : SecondActualPrime) {a : L 31} (ha : a ≠ 0) :
    (actualSecondHeightOne q).valuation PencilSource
      (baseEmbedding familyTwo familyTwo_injective (C a)) = 1 := by
  let : q.val.IsPrime := q.property.1
  let V := actualSecondHeightOne q
  let d := algebraMap PencilBase C₂ (C a)
  change V.valuation PencilSource (algebraMap C₂ PencilSource d) = 1
  apply V.valuation_eq_one_iff_notMem.mpr
  intro hd
  have hu : IsUnit d := ((isUnit_iff_ne_zero.mpr ha).map C).map (algebraMap PencilBase C₂)
  exact V.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hd hu)

theorem secondAdic_trueLabels_unit (q : SecondActualPrime) (j : Fin 31) :
    (actualSecondHeightOne q).valuation PencilSource (trueLabels familyTwo familyTwo_injective j) = 1 := by
  apply secondAdic_constant_unit q
  intro h
  exact MvPolynomial.X_ne_zero j ((IsFractionRing.injective P31 (L 31)) (h.trans (map_zero _).symm))

theorem secondAdic_nat_unit (q : SecondActualPrime) (n : ℕ) (hn : n ≠ 0) :
    (actualSecondHeightOne q).valuation PencilSource (n : PencilSource) = 1 := by
  have h := secondAdic_constant_unit q (a:=(n:L 31)) (Nat.cast_ne_zero.mpr hn)
  rw [map_natCast,map_natCast] at h
  exact h

theorem secondAdic_trueParam_small (q : SecondActualPrime) :
    (actualSecondHeightOne q).valuation PencilSource trueParam < 1 := by
  let : q.val.LiesOver (zeroPrime (L 31)) := q.property.2
  let d := algebraMap PencilBase C₂ X
  have hd : d ∈ q.val := by
    change X ∈ q.val.comap (algebraMap PencilBase C₂)
    rw [←Ideal.under,←q.val.over_def (zeroPrime (L 31))]
    exact Ideal.subset_span (Set.mem_singleton _)
  have ht : algebraMap C₂ PencilSource d=trueParam := baseEmbedding_X familyTwo familyTwo_injective
  rw [←ht]
  exact ((actualSecondHeightOne q).valuation_lt_one_iff_mem _).mpr hd

theorem secondAdic_target_exact (q : SecondActualPrime) (j : Fin 31) :
    (actualSecondHeightOne q).valuation PencilSource (secondOriginalTargetLabels j) =
      ((actualSecondHeightOne q).valuation PencilSource trueParam)^(dst₂ j%2) := by
  rw [secondOriginalTargetLabels,scale,map_mul,secondAdic_trueLabels_unit,one_mul,map_pow]

#print axioms actualSecond_ne_bot
#print axioms secondAdic_trueLabels_unit
#print axioms secondAdic_trueParam_small
#print axioms secondAdic_target_exact
end
end MultiplicationBudget.BReflection.Semilinear
