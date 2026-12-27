module

public import StructureCompetition.Transition45.DivideTwice

/-! Translation by an analytic critical section preserves both derivatives in the free coordinate. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : P} {t : ℝ} {z : P × ℝ} {f g : P × ℝ → ℝ}
variable {c : P → ℝ}

def shift (c : P → ℝ) (z : P × ℝ) := (z.1,z.2+c z.1)
def recenter (c : P → ℝ) (z : P × ℝ) := (z.1,z.2-c z.1)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem shift_back (c : P → ℝ) (z : P × ℝ) : shift c (recenter c z) = z := by
  simp [shift,recenter]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem recenter_back (c : P → ℝ) (z : P × ℝ) : recenter c (shift c z) = z := by
  simp [shift,recenter]

theorem shift_analytic (h : AnalyticAt ℝ c p) (t : ℝ) : AnalyticAt ℝ (shift c) (p,t) :=
  analyticAt_fst.prod (analyticAt_snd.add (h.comp (f := Prod.fst) (x := (p,t)) analyticAt_fst))

theorem recenter_analytic (h : AnalyticAt ℝ c p) (t : ℝ) : AnalyticAt ℝ (recenter c) (p,t) :=
  analyticAt_fst.prod (analyticAt_snd.sub (h.comp (f := Prod.fst) (x := (p,t)) analyticAt_fst))

theorem vertical_shift (hc : AnalyticAt ℝ c p) (h : AnalyticAt ℝ f (shift c (p,t))) :
    vertical (f ∘ shift c) (p,t) = vertical f (shift c (p,t)) := by
  have hd := (vertical_deriv (p := p) (t := t + c p) h).comp t
    ((hasDerivAt_id' t).add_const (c p))
  rw [mul_one] at hd
  exact (vertical_deriv (h.comp (shift_analytic hc t))).unique hd

theorem vertical_twice (hc : AnalyticAt ℝ c p) (h : AnalyticAt ℝ f (shift c (p,t))) :
    vertical (vertical (f ∘ shift c)) (p,t) = vertical (vertical f) (shift c (p,t)) := by
  have he : vertical (f ∘ shift c) =ᶠ[𝓝 (p,t)] (vertical f ∘ shift c) := by
    have hp : Tendsto Prod.fst (𝓝 (p,t)) (𝓝 p) := continuousAt_fst
    filter_upwards [hp.eventually hc.eventually_analyticAt,
      (shift_analytic hc t).continuousAt.eventually h.eventually_analyticAt] with z hd hg
    exact vertical_shift hd hg
  exact (vertical_eq he).trans (vertical_shift hc (vertical_analytic h))

end
end StructureCompetition.Transition45
