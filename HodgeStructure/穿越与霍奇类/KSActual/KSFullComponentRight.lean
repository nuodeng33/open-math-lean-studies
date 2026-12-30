import KSFullComponentLeft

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

def right (s : Vertex) : Decomposition 5 true s (KSIncidence.right (family true) s) :=
  match s with
  | ⟨0,_⟩ => decomposition 5 true 0
      (KSRealign.bundle (twistFor true) (KSBundle.fibre (KSPush.dual (KSPlane.ambient (KSSeed.before true) (KSPlane.admissible 5) false))))
      (upperFull true 5 0 (full0 true)) 0
  | ⟨1,_⟩ => decomposition 5 true 1
      (KSRealign.bundle (twistFor true) (KSBundle.fibre (KSPush.dual (KSPlane.ambient (KSSeed.before true) (KSPlane.admissible 5) true))))
      (upperFull true 5 1 (full1 true)) 0
  | ⟨2,_⟩ => decomposition 5 true 2
      (KSRealign.bundle (twistFor true) (KSBundle.move 5 4 (KSBundle.fibre (KSPush.dual (KSPlane.incoming (KSSeed.before true) (KSPlane.admissible 4) false)))))
      (rightEast true (separate true) false) 1
  | ⟨3,_⟩ => decomposition 5 true 3
      (KSRealign.bundle (twistFor true) (KSBundle.fibre (KSPush.dual (KSPlane.outgoing (KSSeed.before true) (KSPlane.admissible 5) false))))
      (rightWest true (separate true) false) 1
  | ⟨4,_⟩ => decomposition 5 true 4
      (KSRealign.bundle (twistFor true) (KSBundle.fibre (KSPush.dual (KSPlane.outgoing (KSSeed.before true) (KSPlane.admissible 5) true))))
      (rightWest true (separate true) true) 1
  | ⟨5,_⟩ => decomposition 5 true 5
      (KSRealign.bundle (twistFor true) (KSBundle.move 5 4 (KSBundle.fibre (KSPush.dual (KSPlane.incoming (KSSeed.before true) (KSPlane.admissible 4) true)))))
      (rightEast true (separate true) true) 1
  | ⟨6,_⟩ => decomposition 5 true 6
      (KSRealign.bundle (twistFor true) KSBundle.flat)
      (rightLast true (separate true)) 2
  | ⟨7,_⟩ => decomposition 5 true 7
      (KSRealign.bundle (twistFor true) KSBundle.flat)
      (rightFirst true (separate true)) 2
  | ⟨n+8,h⟩ => False.elim (by omega)

end
end KSComponent