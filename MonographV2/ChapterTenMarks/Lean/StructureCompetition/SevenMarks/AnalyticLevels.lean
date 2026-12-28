module

public import StructureCompetition.SevenMarks.AnalyticFrame

/-! SEVEN-MARK-MAX §3. Interpolation and the chart denominators at separated positions. -/
@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section
open scoped ContDiff

def Data.layerMap (d : Data) (b c : Bool) (z : Source) : Layers :=
  solveLevels (d.move z.1).curve.axes (d.move z.1).curve.W b c z.2.1 z.2.2

variable (d : Data) (u : Source) (b c : Bool)

set_option maxHeartbeats 3600000 in
theorem Data.incidence_smooth (b : Bool) (f : Source → Point)
    (hf : ContDiffAt ℝ ω f u) (i : Fin 6) :
    ContDiffAt ℝ ω (fun z : Source => incidence (d.move z.1).curve.axes
      (d.move z.1).curve.W b (f z) i) u := by
  cases b <;> fin_cases i <;>
    simp [incidence,Data.curve,move,perturb,axes,Prefix.u,Prefix.v,Prefix.h,Data.w,
      tangent,cross,Q,polar,rowsVector,readQuad] <;> fun_prop

theorem smooth_left (f : Source → Point) (hf : ContDiffAt ℝ ω f u) :
    ContDiffAt ℝ ω (fun z => leftWeight b (f z)) u := by
  cases b <;> simp only [leftWeight,Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

theorem smooth_right (f : Source → Point) (hf : ContDiffAt ℝ ω f u) :
    ContDiffAt ℝ ω (fun z => rightWeight b (f z)) u := by
  cases b <;> simp only [rightWeight,Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

theorem smooth_separation : ContDiffAt ℝ ω (fun z : Source => separation b c z.2.1 z.2.2) u := by
  unfold separation
  exact ((smooth_left u b (fun z => z.2.1) (by fun_prop)).mul (smooth_right u c (fun z => z.2.2) (by fun_prop))).sub
    ((smooth_left u c (fun z => z.2.2) (by fun_prop)).mul (smooth_right u b (fun z => z.2.1) (by fun_prop)))

theorem Data.layer_smooth (hs : separation b c u.2.1 u.2.2 ≠ 0) (i : Fin 6) :
    ContDiffAt ℝ ω (fun z => (d.layerMap b c z).1 i) u ∧
    ContDiffAt ℝ ω (fun z => (d.layerMap b c z).2 i) u := by
  have l := d.incidence_smooth u b (fun z => z.2.1) (by fun_prop) i
  have r := d.incidence_smooth u c (fun z => z.2.2) (by fun_prop) i
  have inv := (smooth_separation u b c).inv hs
  simp only [layerMap,solveLevels,interpolate,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  exact ⟨inv.mul (((smooth_right u c (fun z => z.2.2) (by fun_prop)).mul l).sub
    ((smooth_right u b (fun z => z.2.1) (by fun_prop)).mul r)),
    inv.mul (((smooth_left u b (fun z => z.2.1) (by fun_prop)).mul r).sub
      ((smooth_left u c (fun z => z.2.2) (by fun_prop)).mul l))⟩

end
end StructureCompetition.SevenMarks
