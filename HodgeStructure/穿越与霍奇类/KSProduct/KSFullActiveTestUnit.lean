import KSFullAnchorChartRight

namespace KSActiveTest
open CategoryTheory CategoryTheory.Limits KSFixedSide
open scoped Matrix Manifold ContDiff
noncomputable section

open KSCocycleRows (Row)
open KSDeck (V)
open KSValuation (fibre atLift act)
open KSConductor (mapped)
open KSAnchor (Mark sees)
open KSBoxMap (functor)
open KSContractSlot (Test)
open KSScanSplit (AtZero)
open scoped KSSite KSOctet KSProbe KSSlit

variable (k : Fin 6) (p : V) {l : Fin 6} {q : V} {B : Row}

theorem unit {M : KSSite.Sheaves} (y : fibre k p M) :
    act k p (𝟙 M) y=y := by
  change (atLift k p).map (𝟙 M) y=y
  rw [CategoryTheory.Functor.map_id]
  rfl

theorem shut (r : Mark ((mapped l q).obj B) 0) :
    act l q (B.d 0 1) r.y=0 :=
  r.closed _ rfl

theorem gone (r : Mark ((mapped l q).obj B) 0) :
    KSEvaluateProduct.along (B.d (-1) 0) (0 : Test l q (B.X (-1))) r.a :=
  fun x => r.kills (-1) (by decide) x

scoped instance flipAdd : functor.flip.Additive := { }
scoped instance flipEach (X : KSSite.Sheaves) : (functor.flip.obj X).Additive := { }

scoped instance flipTotal (A B : Row) : CochainComplex.HasMapBifunctor A B functor.flip :=
  inferInstanceAs (HomologicalComplex.HasMapBifunctor A B functor.flip (.up ℤ))

end
end KSActiveTest