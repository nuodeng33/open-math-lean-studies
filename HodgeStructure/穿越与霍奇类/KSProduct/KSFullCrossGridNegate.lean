import KSFullCrossGridSigns

namespace KSCrossGrid
open CategoryTheory KSCocycleRows KSCarrier KSRectangular
open scoped Matrix Manifold ContDiff
noncomputable section

open CochainComplex.HomComplex
open KSOuter (Vertex)
open NineTable (Edge src dst)
open scoped KSSite KSOctet
variable {U V : Objects Row} (x : Input U) (y : Input V)

open HomologicalComplex
open KSBoxMap (functor)

theorem leftNeg (P : Row) {U W : Row} (f : U ⟶ W) :
    (total.flip.obj P).map (-f) = -(total.flip.obj P).map f := by
  change mapBifunctorMap (-f) (𝟙 P) functor (.up ℤ)=
    -mapBifunctorMap f (𝟙 P) functor (.up ℤ)
  apply HomologicalComplex.Hom.ext
  funext n
  apply mapBifunctor.hom_ext
  intro i j h
  simp

theorem rightNeg (P : Row) {U W : Row} (f : U ⟶ W) :
    (total.obj P).map (-f) = -(total.obj P).map f := by
  change mapBifunctorMap (𝟙 P) (-f) functor (.up ℤ)=
    -mapBifunctorMap (𝟙 P) f functor (.up ℤ)
  apply HomologicalComplex.Hom.ext
  funext n
  apply mapBifunctor.hom_ext
  intro i j h
  simp

theorem anyFirst (a : pairedUp x) (P : Row) :
    pairedSigned (routes (total.flip.obj P) (signedInput x false)) :=
  cancellation x _ (KSTotalLaw.first functor P) (leftNeg P) a false

theorem anySecond (b : pairedUp y) (P : Row) :
    pairedSigned (routes (total.obj P) (signedInput y true)) :=
  cancellation y _ (KSTotalLaw.second functor P) (rightNeg P) b true

end
end KSCrossGrid