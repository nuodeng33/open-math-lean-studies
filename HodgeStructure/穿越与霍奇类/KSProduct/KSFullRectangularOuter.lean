import KSFullRectangularImage

namespace KSRectangular
open CategoryTheory KSCocycleRows KSCarrier
open scoped Matrix Manifold ContDiff
noncomputable section

open CochainComplex.HomComplex
open DerivedCategory (Q)
open KSBoxMap (functor)
open scoped KSSite KSOctet

instance totalExists (A B : Row) : CochainComplex.HasMapBifunctor A B functor :=
  inferInstanceAs (HomologicalComplex.HasMapBifunctor A B functor (.up ℤ))

abbrev total : Row ⥤ Row ⥤ Total := functor.map₂CochainComplex

def mixed {A B P U : Row} (f : Cocycle A B 1) (g : Cocycle P U 1) :=
  (show ShiftedHom (Q.obj ((total.obj A).obj P)) (Q.obj ((total.obj B).obj U)) (2:ℤ) from
    (KSTotalLaw.moved (total.flip.obj P) f).comp
      (KSTotalLaw.moved (total.obj B) g) (show (1:ℤ)+1=2 by decide)) +
    (show ShiftedHom (Q.obj ((total.obj A).obj P)) (Q.obj ((total.obj B).obj U)) (2:ℤ) from
    (KSTotalLaw.moved (total.obj A) g).comp
      (KSTotalLaw.moved (total.flip.obj U) f) (show (1:ℤ)+1=2 by decide))

theorem cross {A B P U : Row} (f : Cocycle A B 1) (g : Cocycle P U 1) :
    mixed f g=0 :=
  KSTotalLaw.transverse functor f g

theorem alongLeft {U : Objects Row} (x : Input U) (e : pairedUp x) (P : Row) :
    signed (routes (total.flip.obj P) x) false :=
  inner _ _ (KSTotalLaw.first functor P) e false

theorem alongRight {U : Objects Row} (y : Input U) (e : pairedUp y) (A : Row) :
    signed (routes (total.obj A) y) true :=
  inner _ _ (KSTotalLaw.second functor A) e true

end
end KSRectangular