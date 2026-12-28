import Chapter10SelectStart
import Chapter10SelectJet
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

theorem moving_mark (v : ℝ) :
    ContinuousAt (fun d => mark (current z r d) z.x0 v) 0 := by
  obtain ⟨hk,hn⟩ := scales z r
  rw [continuousAt_pi]
  intro i
  fin_cases i <;> simp [mark,armCore] <;> fun_prop

theorem moving_slope (v V : ℝ) (h : v ≠ V ∨ (v=0 ∧ V=0)) :
    ContinuousAt (fun d => markSlope (current z r d) z.x0 v V) 0 := by
  rcases h with ne | ⟨rfl,rfl⟩
  · simp only [markSlope,ne,↓reduceIte]
    exact (continuousAt_const (y:=(V-v)⁻¹)).smul ((moving_mark z r V).sub (moving_mark z r v))
  simp only [markSlope,ite_true]
  obtain ⟨hk,hn⟩ := scales z r
  let g (d : Triple) := ((current z r d).k,(current z r d).n)
  have hg : ContinuousAt g 0 := hk.prodMk hn
  change ContinuousAt (fun d => deriv (fiber z.x0 (g d)) 0) 0
  exact (jet_continuous z.x0 (g 0)).comp hg

theorem moving_frame : ContinuousAt (fun d => frame (current z r d)) 0 := by
  obtain ⟨hk,hn⟩ := scales z r
  have he : ContinuousAt (fun d => (current z r d).p.e) 0 :=
    (continuous_apply (2:Fin 3)).continuousAt.comp (current_parameters z r)
  rw [continuousAt_pi]
  intro i
  fin_cases i <;> simp [frame,physicalFrame] <;> fun_prop

private theorem update_at {f : Triple → Thirteen} (h : ContinuousAt f 0) (c : ℝ) :
    ContinuousAt (fun d => Function.update (f d) 0 c) 0 := by
  rw [continuousAt_pi]
  intro i
  by_cases hi : i = 0
  · subst i
    simp only [Function.update_self]
    exact continuousAt_const
  simp only [Function.update_of_ne hi]
  exact continuousAt_pi.mp h i

theorem chart_near (v V : ℝ) (h : v ≠ V ∨ (v=0 ∧ V=0)) :
    Tendsto (fun d => chart (current z r d) z.x0 v V) (𝓝 0)
      (𝓝 (SevenActual.chart z.x0 v V)) := by
  rw [← current_chart z r]
  have hs := moving_slope z r v V h
  have l := update_at ((moving_mark z r v).sub ((continuousAt_const (y:=v)).smul hs)) (-1-z.x0)
  have m := update_at hs (tangentSlope z.x0)
  exact ((moving_frame z r).prodMk (l.prodMk (m.prodMk (continuousAt_const (y:=(v+V,v*V)))))).tendsto

#print axioms current_target
#print axioms chart_near
end
end StructureCompetition.Physical45.CompensationRoots.Chosen
