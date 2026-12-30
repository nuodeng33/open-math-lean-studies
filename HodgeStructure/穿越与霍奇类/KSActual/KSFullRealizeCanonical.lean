import KSFullRealizeDerived

namespace KSRealize
open CategoryTheory HomologicalComplex KSSite KSDown
open scoped Matrix Manifold ContDiff
noncomputable section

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
    [AddCommGroup N] [Module ℂ N] {s t : Fin 6} {U : Nodes L M N} (u : regular s t U)

theorem first (w : KSReduced.realized s (root u) origin (direct normals flat)) :
    represents s (root u) (KSSurface.base s) KSBundle.flat 2 :=
  via _ _ _ origin (KSSurface.origin s) (chartIn (pairChart KSLocale.fixed)) w

theorem second [FiniteDimensional ℂ L] (b : Bool) {E : KSDeck.System L} (l : KSPlane.Lift E)
    (w : KSReduced.realized s (west u b) (upper b L) (direct (normal b) (box l))) :
    represents s (west u b) (KSSurface.left s b) (KSBundle.fibre l) 1 :=
  via _ _ _ (upper b L) (KSSurface.singleLeft s b l)
    (chartIn (singleChart KSLocale.fixed b)) w

theorem third [FiniteDimensional ℂ M] (b : Bool) {E : KSDeck.System M} (l : KSPlane.Lift E)
    (w : KSReduced.realized s (center u b) (full M) (fibre l)) :
    represents s (center u b) Set.univ (KSBundle.fibre l) 0 :=
  via _ _ _ (full M) (KSSurface.allLocal (fibre l)) (fullChart M) w

theorem fourth [FiniteDimensional ℂ N] (b : Bool) {E : KSDeck.System N} (l : KSPlane.Lift E)
    (w : KSReduced.realized s (east u b) (lower s t b N)
      (rebase s t (cartesian (normal b) (box l)))) :
    represents s (east u b) (KSSurface.right s t b)
      (KSBundle.move s t (KSBundle.fibre l)) 1 :=
  via _ _ _ (lower s t b N) (KSSurface.singleRight s t b l)
    (chartOut (singleChart (across s t) b)) w

theorem fifth (w : KSReduced.realized s (endStage u) (endPoint s t)
    (rebase s t (cartesian normals flat))) :
    represents s (endStage u) (KSSurface.last s t) KSBundle.flat 2 :=
  via _ _ _ (endPoint s t) (KSSurface.terminal s t) (chartOut (pairChart (across s t))) w

end
end KSRealize