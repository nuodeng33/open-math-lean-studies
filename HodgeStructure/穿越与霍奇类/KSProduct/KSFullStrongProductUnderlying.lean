import KSFullStrongProductDetection

namespace KSStrongProduct
open CategoryTheory CategoryTheory.Limits KSFixedSide KSActiveTest
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSValuation (atLift)
open KSCocycleRows (Row)
open KSRectangular (total)
open KSBoxMap (functor)
open KSProbe (inspect seen)
open KSAnchor (sees)
open KSLiveScan (wrapped)
open CochainComplex.HomComplex DerivedCategory
open scoped KSSite KSOctet KSProbe KSSlit
variable {k l : Fin 6} {p q : V} {A A' B : Row} {i n : ℤ}
    (f : Cocycle A A' n)

theorem firstGlobal (h : seen k p (KSJet.represented f)) (a : sees l q B i) :
    KSTotalLaw.moved (total.flip.obj B) f ≠ 0 := by
  intro z
  apply first f h a
  rw [z,Functor.map_zero]

theorem secondGlobal (h : seen k p (KSJet.represented f)) (a : sees l q B i) :
    KSTotalLaw.moved (total.obj B) f ≠ 0 := by
  intro z
  apply second f h a
  rw [z,Functor.map_zero]

theorem negated (h : seen k p (KSJet.represented f)) :
    seen k p (KSJet.represented (-f)) := by
  unfold seen KSJet.represented at *
  simp only [CohomologyClass.toShiftedHom_mk,ShiftedHom.map,map_neg,Functor.map_neg,
    Preadditive.neg_comp,neg_ne_zero] at h ⊢
  exact h

end
end KSStrongProduct