import KSFullPreciseTransport

namespace KSPrecise
open CategoryTheory
open scoped Matrix Manifold ContDiff
noncomputable section

open KSNetwork (directRegular oppositeRegular directEdges oppositeEdges)
open KSLocal (Reflection)
open KSCarrier (Arrows verified)
open KSProbe (exactSupports diagram)

def fullLeft (x : Arrows (diagram false)) :=
  verified x ∧ exactSupports 4 5 Reflection.which x ∧ exactArrows 4 5 x

def fullRight (x : Arrows (diagram true)) :=
  verified x ∧ exactSupports 5 4 KSVisible.swap x ∧ exactArrows 5 4 x

def whole := (∃ x, fullLeft x) ∧ ∃ y, fullRight y

theorem atTable (D : KSReceipt.Tables) : whole := by
  obtain ⟨⟨r,a⟩,⟨s,b⟩⟩ := KSConvey.fromTable D
  obtain ⟨_,l,m⟩ := KSLanding.check D
  have w := KSProbe.onGraph (directRegular _) (KSCovering.forward (D false))
      (directEdges (D false)) _ (KSLocus.direct _) l KSProbe.forward r
  have u := KSProbe.onGraph (oppositeRegular _) (KSCovering.backward (D true))
      (oppositeEdges (D true)) _ (KSLocus.opposite _) m KSProbe.backward s
  exact ⟨⟨_,a,w,onGraph (directRegular _) (KSCovering.forward (D false))
      (directEdges (D false)) _ (KSLocus.direct _) l (KSLeading.forward (D false)) r⟩,
    ⟨_,b,u,onGraph (oppositeRegular _) (KSCovering.backward (D true))
      (oppositeEdges (D true)) _ (KSLocus.opposite _) m (KSLeading.backward (D true)) s⟩⟩

theorem all : whole := by
  obtain ⟨D,_⟩ := KSLineage.all.1
  exact atTable D

end
end KSPrecise