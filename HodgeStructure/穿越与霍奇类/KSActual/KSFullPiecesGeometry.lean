import KSFullRealGridFinal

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

structure Pieces (H : Set V) (C : I → Set V) : Prop where
  total : ∀ p, p ∈ H ↔ ∃ i, p ∈ C i
  disjoint : ∀ {p i j}, p ∈ C i → p ∈ C j → i=j
  localize : ∀ i p, p ∈ C i → ∀ᶠ z in 𝓝 p, z ∈ C i ↔ z ∈ H
  action : ∀ i a p, shift a p ∈ C i ↔ p ∈ C i
  outside : staysOut H

theorem included (e : Pieces H C) (i : I) : C i ⊆ H :=
  fun p h => (e.total p).mpr ⟨i,h⟩

theorem separate (e : Pieces H C) (i : I) : staysOut (C i) := by
  intro p t
  by_cases a : p ∈ H
  · obtain ⟨j,v⟩ := (e.total p).mp a
    filter_upwards [e.localize j p v] with z r h
    exact t ((e.disjoint h (r.mpr (included e i h))).symm ▸ v)
  exact (e.outside p a).mono fun _ h d => h (included e i d)

def physical (k : Fin 6) (b : Bool) (s : Vertex) (i : Position b s) :=
  planeMap k ⁻¹' region b s i

theorem complete (k : Fin 6) (b : Bool) (s : Vertex)
    (u : H = planeMap k ⁻¹' levelSet (vertex b s)) (w : staysOut H) :
    Pieces H (physical k b s) := by
  subst H
  refine ⟨?_,?_,?_,?_,w⟩
  · intro p
    rw [setUnion]
    exact Set.mem_iUnion
  · intro p i j h e
    exact stampInj b (KSGrid.shape s) ((Eq.symm h).trans e)
  · intro i p h
    exact (localPlane k).continuous.continuousAt.eventually
      (KSAmbient.occupied b s i (planeMap k p) h)
  intro i a p
  change planeMap k (shift a p) ∈ region b s i ↔ planeMap k p ∈ region b s i
  rw [KSPlane.orbit]

end
end KSPieces