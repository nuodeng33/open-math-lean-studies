import KSFullSegmentProducts

namespace KSComponent
open CategoryTheory CategoryTheory.Limits KSPieces
open scoped Matrix Manifold ContDiff
noncomputable section

open KSTag (Position region)
open KSDeck (V planeMap)
open KSOuter (Vertex)
open KSSegment (Split concentrated part)
open KSConvey (Ambient vertex)
open KSUntie (family twistFor separate)
open KSIncidence (horizontal vertical)
open KSCarrier (Arrows)
open KSProbe (inspect seen)
open NineTable (Edge src dst)
open scoped KSSite KSProbe

/-- Each summand is a genuine single sheaf on the chosen component, with
quasi-isomorphism class given by the same multiplier and degree. -/
structure Decomposition (k : Fin 6) (b : Bool) (s : Vertex) (A : Ambient) where
  parts : Split A (Position b s)
  presented : ∃ W : Type, ∃ (_a : AddCommGroup W), ∃ (_m : Module ℂ W),
    ∃ G : KSTranslate.Transport W, ∃ e : KSBundle.Bundle G, ∃ n : ℤ,
      ∀ j, parts.obj j=vertex k (physical k b s j) e n
  absent : ∀ i, KSPresent.staysOut (physical k b s i)
  selected : ∀ p i, planeMap k p ∈ region b s i → concentrated parts k p i
  outside : ∀ p i, planeMap k p ∉ region b s i → IsZero ((inspect k p).obj (parts.obj i))

def decomposition (k : Fin 6) (b : Bool) (s : Vertex)
    {W : Type} [AddCommGroup W] [Module ℂ W] {G : KSTranslate.Transport W}
    {H : Set V} (r : KSBundle.Bundle G) (e : Pieces H (physical k b s)) (n : ℤ) :
    Decomposition k b s (vertex k H r n) where
  parts := KSSegment.split k r e n
  presented := ⟨W,inferInstance,inferInstance,G,r,n,fun _ => rfl⟩
  absent := KSPieces.separate e
  selected _ i h := KSSegment.unique k r e n i h
  outside p i h := KSPresent.emptyVertex r n (KSPieces.separate e i p h)

end
end KSComponent