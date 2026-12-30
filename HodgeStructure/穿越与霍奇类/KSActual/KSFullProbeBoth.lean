import KSFullProbeAllProducts

namespace KSProbe
open CategoryTheory CategoryTheory.Limits
open scoped Matrix Manifold ContDiff
noncomputable section

open KSNetwork (directRegular oppositeRegular directEdges oppositeEdges)
open KSLocal (Reflection)
open KSCarrier (Arrows verified)
open KSSeed (before)

def diagram (l : Bool) := if l then KSConvey.backward (before true)
  else KSConvey.forward (before false)

def conclusion :=
  (∃ x : Arrows (diagram false), verified x ∧ exactSupports 4 5 Reflection.which x) ∧
    ∃ y : Arrows (diagram true), verified y ∧ exactSupports 5 4 KSVisible.swap y

theorem atTable (D : KSReceipt.Tables) : conclusion := by
  obtain ⟨⟨r,a⟩,⟨s,b⟩⟩ := KSConvey.fromTable D
  obtain ⟨_,l,m⟩ := KSLanding.check D
  exact ⟨⟨_,a,onGraph (directRegular _) (KSCovering.forward (D false))
      (directEdges (D false)) _ (KSLocus.direct _) l forward r⟩,
    ⟨_,b,onGraph (oppositeRegular _) (KSCovering.backward (D true))
      (oppositeEdges (D true)) _ (KSLocus.opposite _) m backward s⟩⟩

theorem all : conclusion := by
  obtain ⟨D,_⟩ := KSLineage.all.1
  exact atTable D

end
end KSProbe