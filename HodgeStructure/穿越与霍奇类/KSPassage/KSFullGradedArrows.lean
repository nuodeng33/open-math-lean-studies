import KSFullClassesHomotopy

namespace KSGraded
open KSChannel KSClasses
open scoped Matrix Manifold ContDiff
noncomputable section

open KSRidge (Diagram r left right last here)
open KSPorts (onSupport)
open KSDeck (V)
open KSBlock (defaultD)
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z] {s t : Fin 6} {L : Diagram X Y Z}

def Proper (s t : Fin 6) (L : Diagram X Y Z) :=
  Diagram.maps s t L ∧ degree L

variable (h : Proper s t L)

include h

theorem a (i : Bool) (z : V) :
    Arrow beginAt (input X) (r z) (left X i z) (L.a i z) :=
  ⟨h.2.1 i z,h.1.1 i z⟩

theorem b (p i : Bool) (z : V) :
    Arrow (input X) (mid Y) (left X i z) (defaultD Y) (L.b p i z) :=
  ⟨h.2.2.1 p i z,h.1.2.1 p i z⟩

theorem c (p j : Bool) (z : V) :
    Arrow (mid Y) (output Z) (defaultD Y) (right s t Z j z) (L.c p j z) :=
  ⟨h.2.2.2.1 p j z,h.1.2.2.1 p j z⟩

theorem d (j : Bool) (z : V) :
    Arrow (output Z) endAt (right s t Z j z) (last s t z) (L.d j z) :=
  ⟨h.2.2.2.2 j z,h.1.2.2.2 j z⟩

end
end KSGraded