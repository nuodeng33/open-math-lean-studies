module

public import StructureCompetition.Transition45.Translate

/-! Simple vertical critical points and preparation with the actual moving critical section. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : P} {t : ℝ} {z : P × ℝ} {f g : P × ℝ → ℝ}

structure Contact (f : P × ℝ → ℝ) (p : P) (t : ℝ) : Prop where
  analytic : AnalyticAt ℝ f (p,t)
  stationary : vertical f (p,t) = 0
  simple : vertical (vertical f) (p,t) ≠ 0

structure Prepared (f : P × ℝ → ℝ) (p : P) (t : ℝ) (c : P → ℝ) (g : P × ℝ → ℝ) : Prop where
  center : AnalyticAt ℝ c p
  critical : Branch (vertical f) 0 p t c
  unit : AnalyticAt ℝ g (p,t)
  nonzero : g (p,t) ≠ 0
  weight : vertical (vertical f) (p,t) = 2*g (p,t)
  identity : ∀ᶠ z in 𝓝 (p,t), f z-f (z.1,c z.1) = (z.2-c z.1)^2 * g z

theorem Contact.prepare [CompleteSpace P] (h : Contact f p t) :
    ∃ c g, Prepared f p t c g := by
  obtain ⟨c,hc,bc⟩ := analytic_branch (vertical_analytic h.analytic)
    (regular_iff.mpr h.simple) h.stationary
  have sh : shift c (p,0) = (p,t) := by simp [shift,bc.start]
  have recentered : recenter c (p,t) = (p,0) := by simp [recenter,bc.start]
  have ha : AnalyticAt ℝ f (shift c (p,0)) := sh.symm ▸ h.analytic
  have ht : ∀ᶠ q in 𝓝 p, vertical (f ∘ shift c) (q,0) = 0 := by
    have hn : Tendsto (fun q => (q,c q)) (𝓝 p) (𝓝 (p,t)) := bc.graph
    filter_upwards [hc.eventually_analyticAt,hn.eventually h.analytic.eventually_analyticAt,
      bc.solves] with q k l e
    have he : shift c (q,0) = (q,c q) := by simp [shift]
    rw [vertical_shift k (he.symm ▸ l),he,e]
  obtain ⟨u,hu,eq,hg⟩ := analytic_square (ha.comp (shift_analytic hc _)) ht
  rw [vertical_twice hc ha,sh] at eq
  refine ⟨c,u ∘ recenter c,hc,bc,hu.comp_of_eq (recenter_analytic hc _) recentered,?_,?_,?_⟩
  · rw [Function.comp_apply,recentered]
    exact fun hz => h.simple (by rw [eq,hz,mul_zero])
  · rwa [Function.comp_apply,recentered]
  have hn : Tendsto (recenter c) (𝓝 (p,t)) (𝓝 (p,0)) := by
    rw [← recentered]
    exact (recenter_analytic hc _).continuousAt
  filter_upwards [hn.eventually hg] with z h
  rw [Function.comp_apply,shift_back] at h
  simpa only [Function.comp_apply,shift,recenter,zero_add] using h

end
end StructureCompetition.Transition45
