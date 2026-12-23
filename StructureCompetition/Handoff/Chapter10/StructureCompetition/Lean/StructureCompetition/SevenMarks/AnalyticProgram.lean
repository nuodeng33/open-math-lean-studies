module

public import StructureCompetition.SevenMarks.AnalyticLevels

/-! SEVEN-MARK-MAX §3. At every separated pair the entire 43-variable chart is real analytic. -/
@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section
open scoped ContDiff

variable (d : Data) (u : Source) (b c : Bool)

set_option maxHeartbeats 4000000 in
theorem Data.base_smooth (i : Fin 6) :
    ContDiffAt ℝ ω (fun z : Source => (d.move z.1).curve.base i) u := by
  fin_cases i <;>
    simp [Data.curve,move,SignedGluing.readSquare,squareTest,sqRows,Rows.combine,rowsVector,
      readQuad,readRows,polar,perturb,Prefix.u,Prefix.v,Prefix.h] <;> fun_prop

set_option maxHeartbeats 4000000 in
theorem Data.step_smooth (i : Fin 6) :
    ContDiffAt ℝ ω (fun z : Source => (d.move z.1).curve.step i) u := by
  fin_cases i <;>
    simp [Data.curve,move,Data.w,productRows,Rows.combine,rowsVector,
      readQuad,readRows,polar,perturb,Prefix.u,Prefix.v,Prefix.h] <;> fun_prop

theorem Data.F_analytic (hs : separation b c u.2.1 u.2.2 ≠ 0) :
    Family u (fun z => (d.evaluateChart b c z).F) := by
  simp only [Data.F,assembly_eq]
  apply (moving_top d u).sq.add
  apply moving_frame d u (v := fun z => (d.evaluateChart b c z).a)
  · intro i
    simp only [evaluateChart,fit,move,Pi.add_apply]
    apply ContDiffAt.analyticAt
    fun_prop
  · intro i
    have h := (d.layer_smooth u b c hs i).1
    change AnalyticAt ℝ (fun z : Source => d.a.2.1 i +
      1/4*((d.move z.1).curve.base i - (d.layerMap b c z).1 i)) u
    exact analyticAt_const.add (analyticAt_const.mul ((d.base_smooth u i).analyticAt.sub h.analyticAt))
  intro i
  simp only [evaluateChart,fit,move,Pi.add_apply]
  apply ContDiffAt.analyticAt
  fun_prop

theorem Data.G_analytic (hs : separation b c u.2.1 u.2.2 ≠ 0) :
    Family u (fun z => (d.evaluateChart b c z).G) := by
  apply moving_frame d u (v := fun z => (d.evaluateChart b c z).b)
  · intro i
    fin_cases i <;> simp [Data.b,Data.w,quadVector,evaluateChart,fit,move] <;>
      apply ContDiffAt.analyticAt <;> fun_prop
  · intro i
    have h := (d.layer_smooth u b c hs i).2
    change AnalyticAt ℝ (fun z : Source => d.N i +
      1/4*((d.move z.1).curve.step i - (d.layerMap b c z).2 i)) u
    exact analyticAt_const.add (analyticAt_const.mul ((d.step_smooth u i).analyticAt.sub h.analyticAt))
  intro i
  simp only [Data.b,evaluateChart,fit,move,Pi.add_apply]
  apply ContDiffAt.analyticAt
  fun_prop

theorem Data.analytic (hs : separation b c u.2.1 u.2.2 ≠ 0) :
    AnalyticAt ℝ (d.programMap b c) u := by
  have old : Family u (fun z => oldValue (moving d z) (d.evaluateChart b c z).oldY) := by
    apply moving_old d u (v := fun z => (d.evaluateChart b c z).oldY)
    intro i
    simp only [evaluateChart,fit,move,Pi.add_apply]
    apply ContDiffAt.analyticAt
    fun_prop
  have out := ((d.F_analytic u b c hs).mul (d.G_analytic u b c hs)).add old
  exact analyticAt_pi_iff.mpr fun i => out i.val

end
end StructureCompetition.SevenMarks
