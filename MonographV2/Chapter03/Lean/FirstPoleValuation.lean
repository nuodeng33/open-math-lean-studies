import FirstPoleTransport
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-! Centers induced by an overfield valuation. The valuation is never
renormalized in the larger field. Regularity is tested at the original
prime of the middle integral closure. -/
namespace MultiplicationBudget.BReflection.GeometricMass
open Ideal
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000

variable {A E Ω Γ : Type} [CommRing A] [Field E] [Field Ω] [Algebra A E]
    [LinearOrderedCommGroupWithZero Γ]
    (ν : Valuation Ω Γ) (φ : E →+* Ω)
    (bound : ∀ a : A, ν (φ (algebraMap A E a)) ≤ 1)
local notation "B" => integralClosure A E

include bound in
theorem integral_bounded (b : B) : ν (φ b.val) ≤ 1 := by
  let F : A →+* ν.integer := (φ.comp (algebraMap A E)).codRestrict ν.integer bound
  exact (Valuation.integer.integers ν).isIntegral_iff_v_le_one.mp
    (IsIntegral.map_of_comp_eq F φ rfl b.property)

def toIntegers : B →+* ν.integer :=
  (φ.comp (algebraMap B E)).codRestrict ν.integer (integral_bounded ν φ bound)

def inducedIdeal : Ideal B :=
  (IsLocalRing.maximalIdeal ν.integer).comap (toIntegers ν φ bound)

theorem induced_mem (b : B) :
    b ∈ inducedIdeal ν φ bound ↔ ν (φ b.val) < 1 := by
  change ¬ IsUnit (toIntegers ν φ bound b) ↔ _
  exact Valuation.Integer.not_isUnit_iff_valuation_lt_one

variable (p : Ideal A)
    (base : ∀ a : A, a ∈ p ↔ ν (φ (algebraMap A E a)) < 1)

def inducedPrime : p.primesOver B := by
  have over : p = (inducedIdeal ν φ bound).under A := by
    ext a
    exact (base a).trans (induced_mem ν φ bound (algebraMap A B a)).symm
  exact ⟨inducedIdeal ν φ bound,by unfold inducedIdeal;infer_instance,⟨over⟩⟩

variable (K : Type) [Field K] [IsDomain A] [IsPrincipalIdealRing A]
    [Algebra A K] [IsFractionRing A K] [Algebra K E] [IsScalarTower A K E]
    [FiniteDimensional K E] [Algebra.IsSeparable K E]

include K in
theorem bounded_iff_regular (hn : p ≠ ⊥) (x : E) :
    ν (φ x) ≤ 1 ↔ regular (inducedPrime ν φ bound p base).val x := by
  let q := inducedPrime ν φ bound p base
  have : Module.IsTorsionFree A E := .trans_faithfulSMul A K E
  have : IsDedekindDomain B := IsIntegralClosure.isDedekindDomain A K E B
  have : Module.Free A B := IsIntegralClosure.module_free A K E B
  have nq : q.val ≠ ⊥ := ne_bot_of_mem_primesOver hn q.property
  have : IsDiscreteValuationRing (Localization.AtPrime q.val) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
      B nq (Localization.AtPrime q.val)
  have unit (b : B) (hb : b ∉ q.val) : ν (φ b.val) = 1 :=
    (integral_bounded ν φ bound b).antisymm
      (le_of_not_gt fun lt => hb ((induced_mem ν φ bound b).mpr lt))
  constructor
  · intro hx
    by_contra h
    obtain ⟨a,b,ha,hb,e⟩ := pole_denominator K q.val h
    have eq := congrArg (fun t => ν (φ t)) e
    simp only [map_mul,unit b hb] at eq
    have small : ν (φ a.val) < 1 := (induced_mem ν φ bound a).mp ha
    exact ((mul_le_of_le_one_left zero_le hx).trans_lt small).ne eq
  · intro h
    obtain ⟨a,b,hb,e⟩ := (regular_iff q.val x).mp h
    have eq := congrArg (fun t => ν (φ t)) e
    simp only [map_mul,unit b hb,mul_one] at eq
    exact eq.trans_le (integral_bounded ν φ bound a)

#print axioms integral_bounded
#print axioms induced_mem
#print axioms inducedPrime
#print axioms bounded_iff_regular
end
end MultiplicationBudget.BReflection.GeometricMass
