import KSFullCrossGridSelect

namespace KSCrossGrid
open CategoryTheory KSCocycleRows KSCarrier KSRectangular
open scoped Matrix Manifold ContDiff
noncomputable section

open CochainComplex.HomComplex
open KSOuter (Vertex)
open NineTable (Edge src dst)
open scoped KSSite KSOctet
variable {U V : Objects Row} (x : Input U) (y : Input V)

def place (U V : Objects Row) (i j : Vertex) : Ambient :=
  DerivedCategory.Q.obj ((total.obj (left U i)).obj (right V j))

def east (e : Edge) (j : Vertex) :
    ShiftedHom (place U V (src e) j) (place U V (dst e) j) (1:ℤ) :=
  KSTotalLaw.moved (total.flip.obj (right V j)) (horizontal (signedInput x false) e)

def west (i : Vertex) (e : Edge) :
    ShiftedHom (place U V i (dst e)) (place U V i (src e)) (1:ℤ) :=
  KSTotalLaw.moved (total.obj (left U i)) (vertical (signedInput y true) e)

theorem cancellationBoth (a b : Edge) :
    (east (V:=V) x a (dst b)).comp (west (U:=U) y (dst a) b) (show (1:ℤ)+1=2 by decide) +
    (west (U:=U) y (src a) b).comp (east (V:=V) x a (src b)) (show (1:ℤ)+1=2 by decide) = 0 :=
  cross (horizontal (signedInput x false) a) (vertical (signedInput y true) b)

def squares :=
  (∀ j, pairedSigned (routes (total.flip.obj (right V j)) (signedInput x false))) ∧
  (∀ i, pairedSigned (routes (total.obj (left U i)) (signedInput y true))) ∧
  ∀ a b, (east (V:=V) x a (dst b)).comp (west (U:=U) y (dst a) b) (show (1:ℤ)+1=2 by decide) +
    (west (U:=U) y (src a) b).comp (east (V:=V) x a (src b)) (show (1:ℤ)+1=2 by decide) = 0

theorem complete (h : pairedUp x) (g : pairedUp y) : squares x y :=
  ⟨fun _ => anyFirst x h _,fun _ => anySecond y g _,cancellationBoth x y⟩

end
end KSCrossGrid