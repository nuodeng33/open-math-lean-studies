import KSFullPresentClosed

namespace KSPresent
open CategoryTheory CategoryTheory.Limits Filter Topology KSProjection
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap surface)
open KSSite (Sheaves)
open KSBundle (Bundle geometric)
open KSValuation (atLift)
open KSConvey (Ambient vertex)
open KSProbe (seen inspect)
open scoped KSProbe KSSite
variable {W : Type} [AddCommGroup W] [Module ℂ W] {G : KSTranslate.Transport W}
    {H : Set V} {k : Fin 6} {p : V}
open KSTurning (Twist)
open KSCarrier (Objects Arrows opening crossing closing)
open KSReframe (simple)
variable {τ : Twist} {s t : Fin 6} {u : Bool → Bool → Fin 6} {U : Objects Ambient}
    {x : Arrows U}


structure Envelope (τ : Twist) (s t : Fin 6) (U : Objects Ambient) : Prop where
  a : necessary s U.root (τ.axis.f ⁻¹' KSSurface.base s)
  b : ∀ i, necessary s (U.west i) (τ.axis.f ⁻¹' KSSurface.left s i)
  c : ∀ j, necessary s (U.east j) (τ.axis.f ⁻¹' KSSurface.right s t j)
  d : necessary s U.finish (τ.axis.f ⁻¹' KSSurface.last s t)

theorem forward (τ : Twist) (L : KSSeed.LatticeMap) :
    Envelope τ 4 5 (KSPhysical.forward τ L) :=
  ⟨criterion τ 4 KSBundle.flat 2 (start 4),
   fun i => criterion τ 4 (KSBundle.fibre (KSPlane.incoming L (KSPlane.admissible 4) i)) 1
     (west 4 i),
   fun j => criterion τ 4 (KSBundle.move 4 5
     (KSBundle.fibre (KSPlane.outgoing L (KSPlane.admissible 5) j))) 1 (east 4 5 j),
   criterion τ 4 KSBundle.flat 2 (finish 4 5)⟩

theorem backward (τ : Twist) (L : KSSeed.LatticeMap) :
    Envelope τ 5 4 (KSPhysical.backward τ L) :=
  ⟨criterion τ 5 KSBundle.flat 2 (start 5),
   fun i => criterion τ 5
     (KSBundle.fibre (KSPush.dual (KSPlane.outgoing L (KSPlane.admissible 5) i))) 1 (west 5 i),
   fun j => criterion τ 5 (KSBundle.move 5 4
     (KSBundle.fibre (KSPush.dual (KSPlane.incoming L (KSPlane.admissible 4) j)))) 1 (east 5 4 j),
   criterion τ 5 KSBundle.flat 2 (finish 5 4)⟩

end
end KSPresent