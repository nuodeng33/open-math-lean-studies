module

public import StructureCompetition.Transition45.Roots

/-! At a zero of the residual, both labels return to the same contact as the wall is approached. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : P} {t : ℝ} {z : P × ℝ} {f g : P × ℝ → ℝ}
variable {c : P → ℝ} {d : ℝ} {u s : P × ℝ → ℝ}

def score (f : P × ℝ → ℝ) (c : P → ℝ) (d : ℝ) (q : P) := wall f c d (q,0)

def input (w : P → ℝ) (i : Bool) (q : P) := (q,radical i (w q))

def root (w : P → ℝ) (s : P × ℝ → ℝ) (i : Bool) (q : P) := s (input w i q)

theorem Fold.at_zero (h : Fold f p t c d u s) (he : f (p,t) = 0) : score f c d p = 0 := by
  simpa only [score,he] using h.through

theorem Fold.score_analytic (h : Fold f p t c d u s) :
    AnalyticAt ℝ (score f c d) p :=
  (h.analytic 0).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem input_start {w : P → ℝ} (he : w p = 0) (i : Bool) :
    input w i p = (p,0) := by simp [input,he,radical_zero]

omit [NormedSpace ℝ P] in
theorem input_continuous {w : P → ℝ} (h : ContinuousAt w p) (i : Bool) :
    ContinuousAt (input w i) p :=
  continuousAt_id.prodMk ((radical_continuous i).continuousAt.comp h)

theorem input_analytic {w : P → ℝ} (h : AnalyticAt ℝ w p) (hp : 0 < w p) (i : Bool) :
    AnalyticAt ℝ (input w i) p :=
  analyticAt_id.prod ((radical_analytic i hp).comp h)

theorem Fold.input_limit (h : Fold f p t c d u s) (he : f (p,t) = 0) (i : Bool) :
    Tendsto (input (score f c d) i) (𝓝 p) (𝓝 (p,0)) := by
  rw [← input_start (h.at_zero he) i]
  exact input_continuous h.score_analytic.continuousAt i

theorem Fold.roots (h : Fold f p t c d u s) (he : f (p,t) = 0) (i : Bool) :
    root (score f c d) s i p = t ∧ ContinuousAt (root (score f c d) s i) p := by
  have eq : root (score f c d) s i p = t := by
    rw [root,input_start (h.at_zero he),h.coordinates.start]
  refine ⟨eq,?_⟩
  rw [ContinuousAt,eq,←h.coordinates.start]
  exact h.coordinates.inverse.continuousAt.tendsto.comp (h.input_limit he i)

end
end StructureCompetition.Transition45
