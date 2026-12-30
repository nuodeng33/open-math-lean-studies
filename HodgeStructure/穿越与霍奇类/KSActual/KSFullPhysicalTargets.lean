import KSFullMovedGlobal

namespace KSPhysical
open CategoryTheory KSSite KSDetection
open scoped Matrix Manifold ContDiff
noncomputable section

open KSTurning (Twist)
open KSConvey (Ambient vertex scale)
open KSCarrier (Objects Arrows Relabel)
open KSRealign (stage stable bundle)

open KSDeck (V)
open KSRegular (Model)
open KSTranslate (Transport)
open KSDown (Stage)
open KSBundle (Bundle)
variable {M W : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup W] [Module ℂ W]
    {S : Model M} {A : KSLevel.Weight M} {X : V → M →+ M} {F : Transport M} {G : Transport W}

def place (τ : Twist) (k : Fin 6) (H : Set V) (b : Bundle G) (i : ℤ) : Ambient :=
  vertex k (τ.axis.f ⁻¹' H) (bundle τ b) i

def realizes (τ : Twist) (a : stable S) (k : Fin 6) (u : Stage S A X F)
    (H : Set V) (b : Bundle G) (i : ℤ) :=
  KSRealize.represents k (stage τ a u) (τ.axis.f ⁻¹' H) (bundle τ b) i

end
end KSPhysical