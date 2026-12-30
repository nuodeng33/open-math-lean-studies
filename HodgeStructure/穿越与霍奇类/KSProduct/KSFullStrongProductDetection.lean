import KSFullLiveScanExchange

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

theorem recover (h : seen k p (KSJet.represented f)) :
    Q.map ((KSConductor.mapped k p).map (Cocycle.equivHomShift.symm f)) ≠ 0 := by
  intro z
  have d := KSLiveScan.upward (atLift k p) _ z
  change (inspect k p).map (Q.map (Cocycle.equivHomShift.symm f))=0 at d
  apply h
  rw [KSJet.represented,CohomologyClass.toShiftedHom_mk,ShiftedHom.map,
    Functor.map_comp,d,zero_comp]

theorem first (h : seen k p (KSJet.represented f)) (a : sees l q B i) :
    (readLeft k p l q).mapDerivedCategory.map
      (KSTotalLaw.moved (total.flip.obj B) f) ≠ 0 := by
  obtain ⟨t⟩ := KSAnchor.toZero a
  exact KSLiveScan.notZero (readLeft k p l q) _ f
    (KSLiveScan.transfer functor B (atLift k p) (readLeft k p l q)
      (Cocycle.equivHomShift.symm f) i (liveLeft k p t) (recover f h))

theorem second (h : seen k p (KSJet.represented f)) (a : sees l q B i) :
    (readRight k p l q).mapDerivedCategory.map
      (KSTotalLaw.moved (total.obj B) f) ≠ 0 := by
  obtain ⟨t⟩ := KSAnchor.toZero a
  have d := KSLiveScan.transfer functor.flip B (atLift k p) (readRight k p l q)
      (Cocycle.equivHomShift.symm f) i (liveRight k p t) (recover f h)
  exact KSLiveScan.notZero (readRight k p l q) _ f
    (KSLiveScan.exchange functor.flip B (readRight k p l q) _ d)

end
end KSStrongProduct