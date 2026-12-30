import KSFullThetaAction
import Mathlib.Geometry.Manifold.VectorBundle.Hom

namespace KSSeed
open KSTorus Filter Topology Bundle
open scoped Matrix Manifold ContDiff
noncomputable section

abbrev Core := VectorBundleCore ℂ Surface Column Surface

scoped instance topAdd (B : Core) (x : Surface) : IsTopologicalAddGroup (B.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup Column)

scoped instance smoothMul (B : Core) (x : Surface) : ContinuousSMul ℂ (B.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℂ Column)

def matrixSection (B : Core) (g : Surface → R2) (x : Surface) :
    TotalSpace FibreMap (fun y => B.Fiber y →L[ℂ] B.Fiber y) :=
  ⟨x,op (g x)⟩

def holomorphic (B : Core) (g : Surface → R2) : Prop :=
  ContMDiff 𝓘(ℂ,P.Space) (𝓘(ℂ,P.Space).prod 𝓘(ℂ,FibreMap)) ω (matrixSection B g)

theorem opMult (A B : R2) : op (A*B) = (op A).comp (op B) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.comp_apply,opEval,opEval,opEval,Matrix.mulVec_mulVec]

structure Presents (T : Period → Pair → R2) (B : Core) : Prop where
  center : ∀ x, B.indexAt x = x
  active : ∀ i, B.baseSet i = (P.chart i).source
  rule : ∀ i j x, B.coordChange i j x = op (CChange T i j x)

namespace Presents
variable {T : Period → Pair → R2} {B : Core} (p : Presents T B)
include p

theorem chartMatrix (g : Surface → R2) {i x : Surface} (h : x ∈ (P.chart i).source) :
    ContinuousLinearMap.inCoordinates Column B.Fiber Column B.Fiber i x i x (op (g x)) =
      op (framed T g i x) := by
  have a : x ∈ B.baseSet (B.indexAt i) := by rw [p.center,p.active];exact h
  rw [B.inCoordinates_eq B _ a a,p.center,p.center,p.rule,p.rule,framed,opMult,opMult]
  rfl

theorem framedAnalytic (g : Surface → R2) (h : holomorphic B g) (i : Surface) :
    ContMDiffAt 𝓘(ℂ,P.Space) 𝓘(ℂ,FibreMap) ω (fun x => op (framed T g i x)) i := by
  have u := ((contMDiffAt_hom_bundle (matrixSection B g)).mp (h i)).2
  apply u.congr_of_eventuallyEq
  filter_upwards [(P.chart i).open_source.mem_nhds (P.source i)] with x hx
  exact (p.chartMatrix g hx).symm

end Presents
end
end KSSeed