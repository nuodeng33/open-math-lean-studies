import KSFullIsolateComplete

namespace KSSegment
open CategoryTheory CategoryTheory.Limits
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSite (Sheaves)
open KSConvey (Ambient)
open KSDeck (V)
open KSProbe (inspect seen)
open scoped KSProbe KSSite
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {A B C : Ambient} {s : Fin 6} {p : V}

/-- A splitting by the actual single-support sheaves, with a test for the
other components at a point of the chosen branch. -/
structure Split (A : Ambient) (I : Type) [Fintype I] where
  obj : I → Ambient
  inc : ∀ i, obj i ⟶ A
  proj : ∀ i, A ⟶ obj i
  same : ∀ i, inc i ≫ proj i = 𝟙 _
  other : ∀ i j, i≠j → inc i ≫ proj j=0
  full : ∑ i, proj i ≫ inc i=𝟙 A

def concentrated (a : Split A I) (s : Fin 6) (p : V) (i : I) :=
  ∀ j, j≠i → IsZero ((inspect s p).obj (a.obj j))

open KSBundle (Bundle geometric)
open KSPieces (Pieces)
open KSIsolate (injection projection)
open KSConvey (vertex)
variable {W : Type} [AddCommGroup W] [Module ℂ W] {G : KSTranslate.Transport W}
    {H : Set V} {L : I → Set V} (k : Fin 6) (b : Bundle G) (e : Pieces H L) (n : ℤ)

include e in
def split : Split (vertex k H b n) I where
  obj i := vertex k (L i) b n
  inc i := (DerivedCategory.singleFunctor Sheaves n).map (injection k e b i)
  proj i := (DerivedCategory.singleFunctor Sheaves n).map (projection k e b i)
  same i := by erw [←Functor.map_comp,KSIsolate.same,CategoryTheory.Functor.map_id]; rfl
  other i j h := by erw [←Functor.map_comp,KSIsolate.different k b e i j h,Functor.map_zero]; rfl
  full := by
    have m := congrArg (DerivedCategory.singleFunctor Sheaves n).map (KSIsolate.complete k b e)
    simp only [Functor.map_sum,Functor.map_comp,CategoryTheory.Functor.map_id] at m
    exact m

theorem unique (i : I) (y : p ∈ L i) : concentrated (split k b e n) k p i := by
  intro j v
  exact KSPresent.emptyVertex b n (KSPieces.separate e j p fun t => v (e.disjoint t y))

end
end KSSegment