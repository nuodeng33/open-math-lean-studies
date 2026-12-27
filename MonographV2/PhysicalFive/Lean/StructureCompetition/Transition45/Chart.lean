module

public import StructureCompetition.Transition45.PositiveRoot

/-! A parameterized inverse with both inverse identities on joint neighborhoods. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
variable {f : P × X → Y} {p : P} {a : X} {b : Y} {s : P × Y → X}

structure Chart (f : P × X → Y) (p : P) (a : X) (b : Y) (s : P × Y → X) : Prop where
  analytic : AnalyticAt ℝ f (p,a)
  regular : Regular f (p,a)
  image : f (p,a) = b
  inverse : AnalyticAt ℝ s (p,b)
  start : s (p,b) = a
  right : ∀ᶠ z in 𝓝 (p,b), f (z.1,s z) = z.2
  left : ∀ᶠ z in 𝓝 (p,a), s (z.1,f z) = z.2

theorem chart (ha : AnalyticAt ℝ f (p,a)) (hr : Regular f (p,a)) (he : f (p,a) = b) :
    ∃ s, Chart f p a b s := by
  obtain ⟨s,hs,br⟩ := analytic_branch (residual_analytic ha b)
    (residual_regular ha |>.mpr hr) ((residual_iff _).mpr he)
  have ht : Tendsto (fun z => ((z.1,f z),z.2)) (𝓝 (p,a)) (𝓝 ((p,b),a)) := by
    rw [← he]
    exact (continuousAt_fst.prodMk ha.continuousAt).prodMk continuousAt_snd
  refine ⟨s,ha,hr,he,hs,br.start,?_,?_⟩
  · exact br.solves.mono fun _ h => (residual_iff _).mp h
  exact (ht.eventually br.unique).mono fun _ h => h ((residual_iff _).mpr rfl)

omit [CompleteSpace P] [CompleteSpace X] [CompleteSpace Y] in
theorem Chart.section (h : Chart f p a b s) :
    Tendsto (fun z => (z.1,s z)) (𝓝 (p,b)) (𝓝 (p,a)) := by
  rw [← h.start]
  exact continuousAt_fst.prodMk h.inverse.continuousAt

end
end StructureCompetition.Transition45
