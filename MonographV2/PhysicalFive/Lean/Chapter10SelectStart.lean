import Chapter10SelectDirection
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Actual solution charts converge to the original seven centers. -/
namespace StructureCompetition.Physical45.CompensationRoots.Chosen
open Marks45 Set Filter Topology SevenActual BoxCheck.Four IsolatedGaps
open Selection (Triple Good assign center shift)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 420000

variable (z : Roots) (r : AtRoot z)

open Classical in
def current (d : Triple) : Config :=
  let p := assign z.x0 (finitePos z) d
  if h : Good p.param then config p h else config (center z.x0) (upper_solution_guards r.hy)

theorem current_ok : ∀ᶠ d in 𝓝 (0:Triple), (current z r d).p = assign z.x0 (finitePos z) d := by
  filter_upwards [Selection.good_near r.hy (finitePos z)] with d h
  unfold current
  dsimp only
  rw [dite_eq_left h]
  rfl

theorem current_zero : current z r 0 = config (center z.x0) (upper_solution_guards r.hy) := by
  have h : Good (center z.x0).param := upper_solution_guards r.hy
  simp only [current, Selection.assign_zero, h, ↓reduceDIte]

theorem current_chart (v V : ℝ) :
    chart (current z r 0) z.x0 v V = SevenActual.chart z.x0 v V := by
  rw [current_zero]
  rfl

theorem current_target :
    cubicTarget (current z r 0) z.x0 = SevenActual.cubicTarget z.x0 := by
  rw [current_zero]
  rfl

theorem current_parameters :
    ContinuousAt (fun d => (current z r d).p.param) 0 := by
  apply (Selection.assign_continuous z.x0 (finitePos z)).continuousAt.congr_of_eventuallyEq
  exact (current_ok z r).mono (fun _ h => congrArg Selection.Datum.param h)

theorem scales :
    ContinuousAt (fun d => (current z r d).k) 0 ∧
    ContinuousAt (fun d => (current z r d).n) 0 := by
  have a : ContinuousAt (fun d => (current z r d).p.a) 0 :=
    (continuous_apply (0:Fin 3)).continuousAt.comp (current_parameters z r)
  have l : ContinuousAt (fun d => (current z r d).p.l) 0 :=
    (continuous_apply (1:Fin 3)).continuousAt.comp (current_parameters z r)
  have hk (d : Triple) : (current z r d).k = root3 (current z r d).p.a := by
    unfold current
    dsimp only
    split <;> rfl
  have hn (d : Triple) : (current z r d).n = (current z r d).p.l / (current z r d).k := by
    unfold current
    dsimp only
    split <;> rfl
  have k : ContinuousAt (fun d => (current z r d).k) 0 := by
    simp_rw [hk]
    exact root3_continuous.continuousAt.comp a
  refine ⟨k, ?_⟩
  simp_rw [hn]
  apply l.div k
  rw [current_zero]
  exact (scale_properties r.hy).1.ne'


#print axioms current_target
#print axioms scales
end
end StructureCompetition.Physical45.CompensationRoots.Chosen
