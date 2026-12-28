import Chapter10SelectChart
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Actual solution charts converge to the original seven centers. -/
namespace StructureCompetition.Physical45.CompensationRoots.Chosen
open Marks45 Set Filter Topology SevenActual BoxCheck.Four IsolatedGaps
open Selection (Triple Good assign center shift)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000


def fiber (y : ℝ) (x : ℝ × ℝ) (v : ℝ) := armCore x.1 x.2 v (lineY y v) (lineZ y v)

theorem jet_continuous (y : ℝ) (x : ℝ × ℝ) :
    ContinuousAt (fun a => deriv (fiber y a) 0) x := by
  have H : ContDiffAt ℝ 1 (Function.uncurry (fiber y)) (x,0) := by
    have hy' : ContDiffAt ℝ 1 (fun a : (ℝ × ℝ) × ℝ => lineY y a.2) (x,0) :=
      by unfold lineY; fun_prop
    have hz' : ContDiffAt ℝ 1 (fun a : (ℝ × ℝ) × ℝ => lineZ y a.2) (x,0) :=
      by unfold lineZ upperArm upperDen upperOff lineY; fun_prop (disch := norm_num)
    rw [contDiffAt_pi]
    intro i
    fin_cases i <;> simp [fiber,Function.uncurry,armCore,solveK,solveE]
      <;> fun_prop (disch := norm_num)
  have h : ContDiffAt ℝ 0 (fun a => fderiv ℝ (fiber y a) 0) x :=
    H.fderiv (g:=fun _ => 0) contDiffAt_const (by simp)
  exact h.continuousAt.clm_apply (continuousAt_const (y:=(1:ℝ)))


#print axioms jet_continuous
end
end StructureCompetition.Physical45.CompensationRoots.Chosen
