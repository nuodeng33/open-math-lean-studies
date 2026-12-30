import KSFullPiecesGeometry

namespace KSPieces
open Filter Topology KSProjection KSTag KSOuter
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSPlane (Δ shift)
open KSOuter.Atlas (levelSet)
open KSPresent (staysOut)
open scoped Classical
variable {I : Type} {H : Set V} {C : I → Set V} {k : Fin 6} {p : V}

variable (b : Bool) (k : Fin 6)
open KSTurning (pull)

theorem full0 (x : KSPatch.D) : x ∈ levelSet (vertex b 0) := by
  rw [KSAmbient.atZone]
  exact ⟨fun h => (Bool.false_ne_true h).elim,fun h => (Bool.false_ne_true h).elim⟩

theorem full1 (x : KSPatch.D) : x ∈ levelSet (vertex b 1) := by
  rw [KSAmbient.atZone]
  exact ⟨fun h => (Bool.false_ne_true h).elim,fun h => (Bool.false_ne_true h).elim⟩

theorem upperFull (s : Vertex) (h : ∀ z, z ∈ levelSet (vertex b s)) :
    Pieces Set.univ (physical k b s) :=
  complete k b s (Set.ext (fun _ => ⟨fun _ => h _,fun _ => Set.mem_univ _⟩))
    (fun p e => (e (Set.mem_univ p)).elim)

variable (L : Atlas.Multiplier KSSeed.Four) {T : Set V}

theorem pullback (s : Vertex)
    (w : staysOut T) (r : ∀ z, ∀ y, planeMap k z=KSPatch.onBase b y →
      (z ∈ T ↔ y ∈ levelSet (vertex b s))) :
    Pieces ((pull b k L).axis.f ⁻¹' T) (physical k b s) := by
  refine complete k b s (Set.ext ?_) ?_
  · intro p
    exact r _ _ (KSTurning.atBase b k L p)
  intro p h
  exact (pull b k L).axis.forward.continuous.continuousAt.eventually (w _ h)

end
end KSPieces