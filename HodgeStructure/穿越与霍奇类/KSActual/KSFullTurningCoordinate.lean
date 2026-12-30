import KSFullIncidenceFinal

namespace KSTurning
open Filter Topology KSOuter KSSeed
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSPlane (Δ shift)
open KSLocale (Axes)
open KSProjection (frame)
open KSPatch (arrange split glue D W)
variable (b : Bool) (k : Fin 6)

/-- The two degree maps in the original integral coordinates, on the actual cover.
The inverse below is only used upstairs. -/
def coordinates : Axes where
  f z := KSPatch.code b k (frame k z)
  g z := (frame k).symm (KSPatch.reverse b k z)
  forward := (KSPatch.codeAnalytic b k).comp (KSProjection.hol k)
  reverse := (KSProjection.inverseHol k).comp (KSPatch.reverseAnalytic b k)
  fg z := by rw [Homeomorph.apply_symm_apply,KSPatch.codeBack]
  gf z := by rw [KSPatch.backCode,Homeomorph.symm_apply_apply]

theorem equivariant (z : V) :
    planeMap k ((coordinates b k).f z) = KSPatch.onBase b (planeMap k z) := by
  change Atlas.project (glue k (arrange (KSPatch.code b k (frame k z)))) =
    KSPatch.onBase b (Atlas.project (frame k z))
  rw [KSPatch.descends,KSPatch.code,KSPatch.packageUnpack,KSPatch.glueSplit]

theorem glueSum {A : Type} [AddCommGroup A] (u v : Four → A) :
    glue k (u+v) = glue k u + glue k v := by
  apply KSDeck.inject k
  rw [KSPatch.splitGlue,KSPatch.additive,KSPatch.splitGlue,KSPatch.splitGlue]

theorem arrangeSum (z w : V) : arrange (z+w)=arrange z+arrange w := by
  funext i
  fin_cases i <;> rfl

theorem frameSum (z w : V) : frame k (z+w)=frame k z+frame k w := by
  change glue k (arrange (z+w))=glue k (arrange z)+glue k (arrange w)
  rw [arrangeSum,glueSum]

theorem preserves (z w : V) :
    (coordinates b k).f (z+w)=(coordinates b k).f z+(coordinates b k).f w := by
  apply (Function.LeftInverse.injective KSPatch.unpackPackage)
  change arrange (KSPatch.code b k (frame k (z+w))) =
    arrange (KSPatch.code b k (frame k z)+KSPatch.code b k (frame k w))
  rw [arrangeSum,KSPatch.code,KSPatch.code,KSPatch.code,
    KSPatch.packageUnpack,KSPatch.packageUnpack,KSPatch.packageUnpack,
    frameSum,KSPatch.plus,KSPatch.additive]

end
end KSTurning