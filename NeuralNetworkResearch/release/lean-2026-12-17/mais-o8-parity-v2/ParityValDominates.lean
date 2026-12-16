import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Data.ZMod.Basic
/-! Axis residue construction. Use domination of a local ring rather
than the absolute-value extension theorem: the only norm information
needed in Appendix B is the relation of two coordinates by divisibility. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Val
open IsLocalRing Polynomial
variable {R K L : Type} [CommRing R] [Field K] [CommRing L] [IsDomain L]

theorem dominate (φ : R →+* K) (hφ : Function.Injective φ) (g : R →+* L) :
    ∃ (V : ValuationSubring K) (f : R →+* V), (∀ x, (f x:K) = φ x) ∧
      ∀ x, residue V (f x) = 0 ↔ g x = 0 := by
  let I := RingHom.ker g
  letI : I.IsPrime := RingHom.ker_isPrime g
  let A := Localization.AtPrime I
  have hunit (y : I.primeCompl) : IsUnit (φ y) := by
    apply isUnit_iff_ne_zero.mpr
    intro e
    have ez : (y:R) = 0 := hφ (e.trans (map_zero φ).symm)
    exact y.2 (ez ▸ I.zero_mem)
  let j : A →+* K := IsLocalization.lift hunit
  obtain ⟨V,hV,hl⟩ := IsLocalRing.exists_factor_valuationRing j
  let e := j.codRestrict V.toSubring hV
  letI : IsLocalHom e := hl
  refine ⟨V,e.comp (algebraMap R A),fun x => IsLocalization.lift_eq hunit x,fun x => ?_⟩
  apply not_iff_not.mp
  change residue V (e (algebraMap R A x)) ≠ 0 ↔ g x ≠ 0
  rw [residue_ne_zero_iff_isUnit,isUnit_map_iff e,
    IsLocalization.AtPrime.isUnit_to_map_iff A I x]
  rfl

#print axioms dominate

end MAIS.CoinLine.Parity.Val
