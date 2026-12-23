module

public import StructureCompetition.Transition45.Chart

/-! A moving nondegenerate interior extremum has an analytic signed square coordinate. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : P} {t : ℝ} {z : P × ℝ} {f g : P × ℝ → ℝ}
variable {c : P → ℝ} {d : ℝ}

def squareCoord (c : P → ℝ) (d : ℝ) (g : P × ℝ → ℝ) (z : P × ℝ) :=
  (z.2-c z.1)*Real.sqrt (d*g z)

theorem coord_analytic (hc : AnalyticAt ℝ c p) (hg : AnalyticAt ℝ g (p,t))
    (pos : 0 < d*g (p,t)) : AnalyticAt ℝ (squareCoord c d g) (p,t) := by
  have h : AnalyticAt ℝ (fun z => d*g z) (p,t) := analyticAt_const.mul hg
  exact (analyticAt_snd.sub (hc.comp (f := Prod.fst) (x := (p,t)) analyticAt_fst)).mul
    ((sqrt_analytic pos).comp_of_eq h rfl)

theorem coord_regular (hc : AnalyticAt ℝ c p) (hg : AnalyticAt ℝ g (p,t))
    (pos : 0 < d*g (p,t)) (he : c p = t) : Regular (squareCoord c d g) (p,t) := by
  have h : AnalyticAt ℝ (fun z => d*g z) (p,t) := analyticAt_const.mul hg
  have hv : AnalyticAt ℝ (fun z => Real.sqrt (d*g z)) (p,t) := (sqrt_analytic pos).comp_of_eq h rfl
  have hd := ((hasDerivAt_id' t).sub_const (c p)).fun_mul (vertical_deriv hv)
  have eq := (vertical_deriv (coord_analytic hc hg pos)).unique hd
  rw [regular_iff,eq,he,sub_self,zero_mul,add_zero,one_mul]
  exact (Real.sqrt_pos.mpr pos).ne'

theorem Prepared.orient (h : Prepared f p t c g) :
    ∃ d : ℝ, (d=1 ∨ d= -1) ∧ AnalyticAt ℝ (squareCoord c d g) (p,t) ∧
      Regular (squareCoord c d g) (p,t) ∧ squareCoord c d g (p,t) = 0 ∧
      ∀ᶠ z in 𝓝 (p,t), d*(f z-f (z.1,c z.1)) = squareCoord c d g z ^ 2 := by
  obtain ⟨d,sign,pos⟩ := choose_orientation h.nonzero
  refine ⟨d,sign,coord_analytic h.center h.unit pos,
    coord_regular h.center h.unit pos h.critical.start,?_,?_⟩
  · simp [squareCoord,h.critical.start]
  have hc : ContinuousAt (fun z => d*g z) (p,t) := continuousAt_const.mul h.unit.continuousAt
  filter_upwards [h.identity,hc.eventually (eventually_gt_nhds pos)] with z he hz
  rw [he,squareCoord,mul_pow,Real.sq_sqrt hz.le]
  ring

end
end StructureCompetition.Transition45
