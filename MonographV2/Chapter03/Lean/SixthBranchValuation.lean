import SixthBranchForce
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.PowerSeries.Basic

/-! A valuation centered on the chosen series ring supplies all local
data, including the characteristic-zero residue embedding. -/
namespace MF25.ReflectionSixthPacket.Lift
open IsLocalRing PowerSeries
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
variable {E K : Type} [Field E] [Field K] (V : ValuationSubring E)

abbrev Closure (V : ValuationSubring E) := AlgebraicClosure (ResidueField V)

def residueMap : V →+* Closure V :=
  (algebraMap (ResidueField V) (Closure V)).comp (residue V)

theorem from_ring : Reduction V.valuation V.subtype (residueMap V) := by
  refine ⟨V.valuation_le_one,fun z hz => ⟨⟨z,V.mem_of_valuation_le_one z hz⟩,rfl⟩,
    ?_,V.subtype_injective⟩
  intro x
  change V.valuation (x : E)<1 ↔ algebraMap (ResidueField V) (Closure V) (residue V x)=0
  rw [←V.valuation_lt_one_iff,←residue_eq_zero_iff]
  exact (map_eq_zero_iff _ (algebraMap (ResidueField V) (Closure V)).injective).symm

variable (ι : K⟦X⟧ →+* E) (integral : ∀ z : K⟦X⟧, V.valuation (ι z)≤1)

def constants (h : ∀ z : K⟦X⟧, V.valuation (ι z)≤1) : K →+* V :=
  (ι.comp C).codRestrict V.toSubring (fun t => V.mem_of_valuation_le_one _ (h (C t)))

include integral in
theorem constants_commute : V.subtype.comp (constants V ι integral)=ι.comp C := by
  ext t
  rfl

include integral in
theorem residue_characteristic [CharZero K] : CharZero (Closure V) :=
  charZero_of_injective_ringHom ((residueMap V).comp (constants V ι integral)).injective

#print axioms from_ring
#print axioms constants_commute
#print axioms residue_characteristic
end
end MF25.ReflectionSixthPacket.Lift
