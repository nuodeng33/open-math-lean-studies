import OriginalQuotientIso
import Mathlib.RingTheory.Localization.AtPrime.Basic
open Polynomial
namespace MultiplicationBudget.BCoordAlgebra
open OrderedB
noncomputable section
variable {A : Type} [CommRing A] [Nontrivial A] [Algebra ℚ A]
set_option maxHeartbeats 800000
set_option maxRecDepth 12000

def affinePrime (q:A[X]) (hq:Centered q 32) (p:Ideal (ElevenAlgebra q)) : Ideal (AffineAlgebra q) :=
  p.comap (originalQuotientIso q hq).toRingHom
instance (q:A[X]) (hq:Centered q 32) (p:Ideal (ElevenAlgebra q)) [p.IsPrime] :
    (affinePrime q hq p).IsPrime :=
  Ideal.IsPrime.comap _

/-- Exact local scheme at each corresponding prime, including nonreduced
local structure, not a comparison solely of residue fields. -/
def originalLocalIso (q:A[X]) (hq:Centered q 32) (p:Ideal (ElevenAlgebra q)) [p.IsPrime] :
    Localization.AtPrime (affinePrime q hq p) ≃ₐ[A] Localization.AtPrime p :=
  Localization.localAlgEquiv _ _ (originalQuotientIso q hq) rfl

theorem weightedLocalLength_eq (q:A[X]) (hq:Centered q 32) (p:Ideal (ElevenAlgebra q)) [p.IsPrime] :
    Module.length A (Localization.AtPrime (affinePrime q hq p))=
      Module.length A (Localization.AtPrime p) :=
  (originalLocalIso q hq p).toLinearEquiv.length_eq

omit [CommRing A] [Nontrivial A] [Algebra ℚ A] in
lemma ring_length_eq_of_iso {R S:Type} [CommRing R] [CommRing S] (e:R≃+*S) :
    Module.length R R=Module.length S S := by
  rw [Module.length_eq_height,Module.length_eq_height]
  change Order.height (⊤:Ideal R)=Order.height (⊤:Ideal S)
  simpa only [map_top] using Order.height_orderIso e.idealComapOrderIso ⊤

theorem localArtinLength_eq (q:A[X]) (hq:Centered q 32) (p:Ideal (ElevenAlgebra q)) [p.IsPrime] :
    Module.length (Localization.AtPrime (affinePrime q hq p)) (Localization.AtPrime (affinePrime q hq p)) =
      Module.length (Localization.AtPrime p) (Localization.AtPrime p) := by
  rw [Module.length_eq_height,Module.length_eq_height]
  change Order.height (⊤:Ideal (Localization.AtPrime (affinePrime q hq p))) = Order.height (⊤:Ideal (Localization.AtPrime p))
  simpa only [map_top] using Order.height_orderIso (originalLocalIso q hq p).toRingEquiv.idealComapOrderIso ⊤

#print axioms originalLocalIso
#print axioms weightedLocalLength_eq
#print axioms localArtinLength_eq
end
end MultiplicationBudget.BCoordAlgebra
