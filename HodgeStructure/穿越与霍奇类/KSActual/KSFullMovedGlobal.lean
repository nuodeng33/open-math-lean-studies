import KSFullMovedSingletons

namespace KSMoved
open CategoryTheory KSSite KSDetection KSRealign
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSRidge (Diagram)
open KSNetwork (Nodes regular compatible)
open KSCarrier (Objects Arrows Relabel)
open DerivedCategory (Q)
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z]
variable {s t : Fin 6} {L : Diagram X Y Z} {N : Nodes X Y Z}
    (τ : KSTurning.Twist) (h : regular s t N) (u : KSSheaf.diagram s t L) (v : compatible s t N L)

open KSCarrier (opening crossing closing)
open KSConvey (Ambient)
open KSRealign (finite product)
open KSProbe (seen)
open scoped KSProbe
open KSDeck (surface)
open KSReframe (simple)
open KSRidge (here)
open KSCarrier (opening crossing closing)

variable {U : Objects Ambient} (x : Arrows U) (k : Bool → Bool → Fin 6)

theorem actual {d : ℤ} {A B : Ambient} (f : ShiftedHom A B d) (s : Fin 6) (p : V)
    (y : seen s p f) : f ≠ 0 := by
  intro e
  apply y
  rw [e,Functor.map_zero]

theorem allLive (y : along τ s t k x) : KSCarrier.productsLive x := by
  have e (l : Fin 6) : KSDeck.planeMap s (τ.axis.f (τ.axis.g 0)) ∈ surface l := by
    rw [τ.axis.fg]
    exact (KSProbe.samePoint s l 0).mp (KSRidge.origin s l)
  exact ⟨fun r i => actual _ _ _ (y.1 _ r i (e s)),
    fun i j r => actual _ _ _ (y.2.1 _ i j r (e _)),
    fun r j => actual _ _ _ (y.2.2 _ r j (e t))⟩

theorem checks (w : KSNetwork.products s t L N) (a : KSVisible.allProducts s t L k) :
    KSCarrier.verified (chain τ h u v) := by
  have c := squares τ h u v w
  have b := allLive τ _ k (footprint τ h u v k a)
  exact ⟨c,b,KSCarrier.individual _ b,KSCarrier.cancel _ c⟩

end
end KSMoved