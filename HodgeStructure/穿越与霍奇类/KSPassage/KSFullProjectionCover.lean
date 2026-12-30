import KSFullProjectionSheets

namespace KSProjection
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSPlane (Δ shift)
open KSPatch (D W)
open KSOuter
open KSSections (Open)
variable {k s t : Fin 6}

theorem addFrame (k : Fin 6) (x y : V) : frame k (x+y) = frame k x + frame k y := by
  apply KSDeck.inject k
  change KSPatch.split k (KSPatch.glue k _) =
    KSPatch.split k (KSPatch.glue k _ + KSPatch.glue k _)
  rw [KSPatch.additive,KSPatch.splitGlue,KSPatch.splitGlue,KSPatch.splitGlue]
  funext i
  fin_cases i <;> rfl

theorem addPlane (k : Fin 6) (x y : V) : planeMap k (x+y) = planeMap k x + planeMap k y := by
  change Atlas.project (frame k (x+y)) = _
  rw [addFrame]
  funext i
  exact map_add KSSeed.quotient _ _

def groupMap (k : Fin 6) : V →+ D where
  toFun := planeMap k
  map_zero' := by
    have h := addPlane k 0 0
    rwa [zero_add,left_eq_add] at h
  map_add' := addPlane k

theorem discreteKernel (k : Fin 6) : IsDiscrete ((groupMap k).ker : Set V) := by
  have t : IsLocalHomeomorph (groupMap k) := localPlane k
  apply t.isLocalHomeomorphOn.isDiscrete_of_image
  apply (Set.finite_singleton (0:D)).isDiscrete.mono
  rintro _ ⟨x,h,rfl⟩
  exact h

theorem covering (k : Fin 6) : IsCoveringMap (planeMap k) := by
  have t : IsLocalHomeomorph (groupMap k) := localPlane k
  have q := t.isOpenMap.isQuotientMap t.continuous (onto k)
  exact (q.isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom (f:=groupMap k)
    (discreteKernel k)).isCoveringMap

end
end KSProjection