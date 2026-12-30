import KSFullComponentTyped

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

def left (s : Vertex) : Decomposition 4 false s (KSIncidence.left (family false) s) :=
  match s with
  | ⟨0,_⟩ => decomposition 4 false 0
      (KSRealign.bundle (twistFor false) (KSBundle.fibre (KSPlane.ambient (KSSeed.before false) (KSPlane.admissible 4) false)))
      (upperFull false 4 0 (full0 false)) 0
  | ⟨1,_⟩ => decomposition 4 false 1
      (KSRealign.bundle (twistFor false) (KSBundle.fibre (KSPlane.ambient (KSSeed.before false) (KSPlane.admissible 4) true)))
      (upperFull false 4 1 (full1 false)) 0
  | ⟨2,_⟩ => decomposition 4 false 2
      (KSRealign.bundle (twistFor false) (KSBundle.fibre (KSPlane.incoming (KSSeed.before false) (KSPlane.admissible 4) false)))
      (leftWest false (separate false) false) 1
  | ⟨3,_⟩ => decomposition 4 false 3
      (KSRealign.bundle (twistFor false) (KSBundle.move 4 5 (KSBundle.fibre (KSPlane.outgoing (KSSeed.before false) (KSPlane.admissible 5) false))))
      (leftEast false (separate false) false) 1
  | ⟨4,_⟩ => decomposition 4 false 4
      (KSRealign.bundle (twistFor false) (KSBundle.move 4 5 (KSBundle.fibre (KSPlane.outgoing (KSSeed.before false) (KSPlane.admissible 5) true))))
      (leftEast false (separate false) true) 1
  | ⟨5,_⟩ => decomposition 4 false 5
      (KSRealign.bundle (twistFor false) (KSBundle.fibre (KSPlane.incoming (KSSeed.before false) (KSPlane.admissible 4) true)))
      (leftWest false (separate false) true) 1
  | ⟨6,_⟩ => decomposition 4 false 6
      (KSRealign.bundle (twistFor false) KSBundle.flat)
      (leftFirst false (separate false)) 2
  | ⟨7,_⟩ => decomposition 4 false 7
      (KSRealign.bundle (twistFor false) KSBundle.flat)
      (leftLast false (separate false)) 2
  | ⟨n+8,h⟩ => False.elim (by omega)

end
end KSComponent