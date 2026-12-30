import KSFullGeometricLocusScalars

namespace KSGeometricLocus
open CategoryTheory HomologicalComplex
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSCocycleRows (Row)
open KSFixedSide (readLeft)
open KSAnchor (sees)
open KSBoxMap (functor)
open KSValuation (atLift)
open KSScanRow (total changeFirst)
open KSLiveScan (wrapped)
open DerivedCategory
open scoped KSSite KSOctet KSProbe KSSlit KSRealStalk KSBoxBlock
variable {k l : Fin 6} {p q : V} {A B : Row} {i j : ℤ}

open KSOuter (Vertex vertex)
open KSOuter.Atlas (levelSet)
open KSSeed (before)
open KSCocycleRows (negative positive)
open KSCrossGrid (left right)

abbrev table (i j : Vertex) :=
  total functor (left (positive (before false)) i) (right (negative (before true)) j)

abbrev lens (p q : V) := atStalk (RingHom.id (KSBoxAt.coeff 4 5 p q))
def occupied (i j : Vertex) (p q : V) : Prop :=
  planeMap 4 p ∈ levelSet (vertex false i) ∧ planeMap 5 q ∈ levelSet (vertex true j)

theorem outside (i j : Vertex) (e : ¬occupied i j p q) :
    KSVanish.void ((lens p q).obj (table i j)) := by
  by_cases h : planeMap 4 p ∈ levelSet (vertex false i)
  · have t := KSEmptyChart.missingRight (before true) q j (fun u => e ⟨h,u⟩)
    exact KSVanish.offRight (k:=4) (p:=p) _ _ t
  have t := KSEmptyChart.missingLeft (before false) p i h
  exact KSVanish.offLeft (l:=5) (q:=q) _ _ t

theorem locus (i j : Vertex) :
    (¬∀ n, ((lens p q).obj (table i j)).ExactAt n) ↔ occupied i j p q := by
  constructor
  · intro h
    by_contra u
    exact h (ofVoid _ (outside i j u))
  intro h
  exact retains (KSAnchorChart.activeLeft _ _ _ h.1) (KSAnchorChart.activeRight _ _ _ h.2)

theorem contractible (i j : Vertex) :
    KSVanish.void ((lens p q).obj (table i j)) ↔ ¬occupied i j p q :=
  ⟨fun w e => (locus i j).mpr e (ofVoid _ w),outside i j⟩

end
end KSGeometricLocus