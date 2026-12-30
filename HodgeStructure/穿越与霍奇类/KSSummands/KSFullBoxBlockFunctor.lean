import KSFullMapBlockDifferential

namespace KSBoxBlock
open CategoryTheory CategoryTheory.Limits KSBoxAt
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSValuation (atLift)
open KSConductor (mapped)
open KSCocycleRows (Row)
open scoped KSSite KSOctet KSProbe KSSlit KSRealStalk
variable (k l : Fin 6) (p q : V) (A B : Row)

abbrev localBox :=
  KSBoxLocal.functor (KSRealStalk.first k l p q) (KSRealStalk.second k l p q)

scoped instance localTotal (U : CochainComplex (KSJet.Cat p) ℤ)
    (V' : CochainComplex (KSJet.Cat q) ℤ) :
    CochainComplex.HasMapBifunctor U V' (localBox k l p q) :=
  inferInstanceAs (HomologicalComplex.HasMapBifunctor U V' (localBox k l p q) (.up ℤ))

scoped instance sums (I : Type) :
    PreservesColimitsOfShape (Discrete I) (actual k l p q) :=
  KSSlit.colimits _ _

abbrev entry (i j : ℤ) :
    KSScanRow.slot (localBox k l p q) ((mapped k p).obj A) ((mapped l q).obj B) i j ≅
      (actual k l p q).obj (KSScanRow.slot KSBoxMap.functor A B i j) :=
  comparison k l p q _ _

theorem data :
    KSMapBlock.coherent KSBoxMap.functor (localBox k l p q) (actual k l p q)
      A B ((mapped k p).obj A) ((mapped l q).obj B) (entry k l p q A B) := by
  constructor
  · intro i j
    have e := KSBoxAt.natural k l p q (A.d i (i+1)) (𝟙 (B.X j))
    unfold KSBoxAt.map at e
    rw [CategoryTheory.Functor.map_id] at e
    exact e
  intro i j
  have e := KSBoxAt.natural k l p q (𝟙 (A.X i)) (B.d j (j+1))
  unfold KSBoxAt.map at e
  rw [CategoryTheory.Functor.map_id] at e
  exact e

def iso :
    KSScanRow.total (localBox k l p q) ((mapped k p).obj A) ((mapped l q).obj B) ≅
    ((actual k l p q).mapHomologicalComplex (.up ℤ)).obj
      (KSScanRow.total KSBoxMap.functor A B) :=
  KSMapBlock.complexIso _ _ _ _ _ _ _ _ (data k l p q A B)

end
end KSBoxBlock