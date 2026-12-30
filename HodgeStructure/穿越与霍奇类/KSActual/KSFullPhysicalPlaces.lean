import KSFullPhysicalTargets

namespace KSPhysical
open CategoryTheory KSSite KSDetection
open scoped Matrix Manifold ContDiff
noncomputable section

open KSTurning (Twist)
open KSConvey (Ambient vertex scale)
open KSCarrier (Objects Arrows Relabel)
open KSRealign (stage stable bundle)
open KSDeflate (origin endPoint upper lower full flat)
open KSTranslate (direct cartesian rebase normals normal box fibre)
open KSDetection (root west center east endStage)
open KSNetwork (regular Nodes directRegular oppositeRegular)
open KSPlane (admissible ambient)
open KSPush (dual)
open KSDeck (PairFibre FourFibre)
open KSSpine (PB PM)
open KSStratum (chartIn chartOut pairChart singleChart fullChart)
open KSLocale (across)

variable {L M N : Type} [AddCommGroup L] [Module ℂ L] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {s t : Fin 6} {U : Nodes L M N} (τ : Twist) (u : regular s t U)

theorem first (w : KSReduced.realized s (root u) origin (direct normals flat)) :
    realizes τ (KSRealign.finite _) s (root u) (KSSurface.base s) KSBundle.flat 2 :=
  KSRealign.transfer τ (KSRealign.finite _) (KSRealign.finite _) origin s (root u) KSBundle.flat
    (KSSurface.origin s) (chartIn (pairChart KSLocale.fixed)) w

theorem second [FiniteDimensional ℂ L] (b : Bool) {E : KSDeck.System L} (l : KSPlane.Lift E)
    (w : KSReduced.realized s (west u b) (upper b L) (direct (normal b) (box l))) :
    realizes τ (KSRealign.finite _) s (west u b) (KSSurface.left s b) (KSBundle.fibre l) 1 :=
  KSRealign.transfer τ (KSRealign.finite _) (KSRealign.finite _) (upper b L) s (west u b) (KSBundle.fibre l)
    (KSSurface.singleLeft s b l)
    (chartIn (singleChart KSLocale.fixed b)) w

theorem third [FiniteDimensional ℂ M] (b : Bool) {E : KSDeck.System M} (l : KSPlane.Lift E)
    (w : KSReduced.realized s (center u b) (full M) (fibre l)) :
    realizes τ (KSRealign.finite _) s (center u b) Set.univ (KSBundle.fibre l) 0 :=
  KSRealign.transfer τ (KSRealign.finite _) (KSRealign.finite _) (full M) s (center u b) (KSBundle.fibre l)
    (KSSurface.allLocal (fibre l)) (fullChart M) w

theorem fourth [FiniteDimensional ℂ N] (b : Bool) {E : KSDeck.System N} (l : KSPlane.Lift E)
    (w : KSReduced.realized s (east u b) (lower s t b N)
      (rebase s t (cartesian (normal b) (box l)))) :
    realizes τ (KSRealign.product _ _) s (east u b) (KSSurface.right s t b)
      (KSBundle.move s t (KSBundle.fibre l)) 1 :=
  KSRealign.transfer τ (KSRealign.product _ _) (KSRealign.product _ _) (lower s t b N) s (east u b) (KSBundle.move s t (KSBundle.fibre l))
    (KSSurface.singleRight s t b l)
    (chartOut (singleChart (across s t) b)) w

theorem fifth (w : KSReduced.realized s (endStage u) (endPoint s t)
    (rebase s t (cartesian normals flat))) :
    realizes τ (KSRealign.product _ _) s (endStage u) (KSSurface.last s t) KSBundle.flat 2 :=
  KSRealign.transfer τ (KSRealign.product _ _) (KSRealign.product _ _) (endPoint s t) s (endStage u) KSBundle.flat
    (KSSurface.terminal s t) (chartOut (pairChart (across s t))) w

end
end KSPhysical