import DropUnion.GrassmannianCore
import Prop47ActualFrameStep
import Prop47ActualGaugeReadout
namespace MultiplicationBudget.DropUnion
open Set Filter Topology

/-- The extracted physical fixed-point submodule is definitionally identical
to the published unextracted GrassmannianCore submodule. -/
theorem prop47_frameCore_subspace_compat (P : Mat33) :
    Prop47FrameCore.subspaceOfProj P = subspaceOfProj P := rfl

/-- The original physical matrix-vector linear map is unchanged. -/
theorem prop47_frameCore_lin_compat (P : Mat33) :
    Prop47FrameCore.matVec33Lin P = matVec33Lin P := rfl

/-- Original full-namespace close-projector statement, with unchanged
source coordinates, norm threshold and original fixed submodule. -/
theorem prop47_closeProjector_inj_original {P Q : Mat33} (h : ‖P-Q‖<1/33) :
    InjOn (matVec33 Q) (subspaceOfProj P) := by
  rw [←prop47_frameCore_subspace_compat]
  exact prop47_closeProjector_inj h

#print axioms prop47_frameCore_subspace_compat
#print axioms prop47_frameCore_lin_compat
#print axioms prop47_closeProjector_inj_original
end MultiplicationBudget.DropUnion
