import KSFullCharts
import Mathlib.Geometry.Manifold.Algebra.LieGroup

namespace KSTorus.Mark
open KSClifford Topology Filter
open scoped Matrix Manifold ContDiff
noncomputable section
variable {N : Type*} [Fintype N] [DecidableEq N] (P : Mark N)

theorem postAnalytic {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {f : Y → P.Space} {x : Y} {y : T N} (hf : ContDiffAt ℂ ω f x)
    (hy : P.exp (f x) = y) :
    ContDiffAt ℂ ω (fun z => P.chart y (P.exp (f z))) x := by
  have h : P.exp (f x) ∈ (P.chart y).source := by rw [hy]; exact P.source _
  have a : ContDiffAt ℂ ω (fun z => P.chart y (P.exp (f x)) + (f z-f x)) x :=
    contDiffAt_const.add (hf.sub contDiffAt_const)
  exact a.congr_of_eventuallyEq (hf.continuousAt.eventually (P.transition h))

theorem expContinuous : Continuous P.exp := by
  have k : Continuous (proj (N:=N)) := localProj.continuous
  exact k.comp (P.home.symm.continuous)

theorem expAnalytic : ContMDiff 𝓘(ℂ,P.Space) 𝓘(ℂ,P.Space) ω P.exp := by
  intro x
  apply contMDiffAt_iff.mpr
  refine ⟨P.expContinuous.continuousAt,?_⟩
  exact (P.postAnalytic (x:=x) (f:=id) (y:=P.exp x) contDiffAt_id rfl).contDiffWithinAt

theorem negAnalytic : ContMDiff 𝓘(ℂ,P.Space) 𝓘(ℂ,P.Space) ω (fun t : T N => -t) := by
  intro x
  apply contMDiffAt_iff.mpr
  refine ⟨continuous_neg.continuousAt,?_⟩
  apply ContDiffAt.contDiffWithinAt
  change ContDiffAt ℂ ω (fun z => P.chart (-x) (-(P.chart x).symm z)) (P.chart x x)
  rw [P.chartInverse]
  simpa only [map_neg] using
    (P.postAnalytic (x:=P.chart x x) (f:=fun z => -z) (y:=-x) contDiffAt_id.neg
      (by rw [map_neg,P.expHere]))

theorem addAnalytic :
    ContMDiff (𝓘(ℂ,P.Space).prod 𝓘(ℂ,P.Space)) 𝓘(ℂ,P.Space) ω
      (fun t : T N × T N => t.1 + t.2) := by
  intro x
  apply contMDiffAt_iff.mpr
  refine ⟨(continuous_fst.add continuous_snd).continuousAt,?_⟩
  apply ContDiffAt.contDiffWithinAt
  change ContDiffAt ℂ ω (fun z : P.Space × P.Space =>
      P.chart (x.1+x.2) ((P.chart x.1).symm z.1 + (P.chart x.2).symm z.2))
      (P.chart x.1 x.1,P.chart x.2 x.2)
  rw [P.chartInverse,P.chartInverse]
  simpa only [map_add] using
    P.postAnalytic (x:=(P.chart x.1 x.1,P.chart x.2 x.2)) (f:=fun z => z.1+z.2)
      (y:=x.1+x.2) (contDiffAt_fst.add contDiffAt_snd) (by simp only [map_add,P.expHere])

instance lie : LieAddGroup 𝓘(ℂ,P.Space) ω (T N) where
  contMDiff_add := P.addAnalytic
  contMDiff_neg := P.negAnalytic

end
end KSTorus.Mark
