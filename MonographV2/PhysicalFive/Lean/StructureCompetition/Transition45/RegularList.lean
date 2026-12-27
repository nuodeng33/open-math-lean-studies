module

public import StructureCompetition.Transition45.Implicit

/-! All nearby roots are regular. A single analytic branch per label exhausts the fixed region. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
variable {I S : Type*} [Finite I] [MetricSpace S] {p : P} {K : Set X} {f : P × X → Y}
    {y : Y} {v : P × X → S} {G : Set (P × X)} {x : I → X}

theorem Central.continue_list (h : Central K f y v G p x)
    (ha : ∀ i, AnalyticAt ℝ f (p,x i)) (hr : ∀ i, Regular f (p,x i)) :
    ∃ s : I → P → X, (∀ i, AnalyticAt ℝ (s i) p ∧ Branch f y p (x i) (s i)) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ q in 𝓝 p,
        ListAt K f y v G δ q (fun i => s i q) ∧
        (∀ a ∈ fiber K f y q, Regular f (q,a)) ∧
        (∀ i, AnalyticAt ℝ (s i) q) := by
  choose s an branch using fun i => analytic_branch (ha i) (hr i) (h.roots i)
  obtain ⟨δ,hd,hδ⟩ := h.stable branch
  have reg : ∀ᶠ q in 𝓝 p, ∀ i, Regular f (q,s i q) ∧ AnalyticAt ℝ (s i) q := by
    refine eventually_all.mpr fun i => ?_
    exact ((branch i).graph.eventually ((hr i).near (ha i))).and (an i).eventually_analyticAt
  refine ⟨s,fun i => ⟨an i,branch i⟩,δ,hd,?_⟩
  filter_upwards [hδ,reg] with q list ok
  refine ⟨list,?_,fun i => (ok i).2⟩
  rw [list.exact_range]
  rintro _ ⟨i,rfl⟩
  exact (ok i).1

theorem Central.counts (h : Central K f y v G p x)
    (ha : ∀ i, AnalyticAt ℝ f (p,x i)) (hr : ∀ i, Regular f (p,x i)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ q in 𝓝 p,
      (fiber K f y q).Finite ∧ (shapes K f y v q).Finite ∧
      (fiber K f y q).ncard = Nat.card I ∧ (shapes K f y v q).ncard = Nat.card I ∧
      (∀ a ∈ fiber K f y q, a ∈ interior K ∧ (q,a) ∈ G ∧ Regular f (q,a)) ∧
      ∀ a ∈ fiber K f y q, ∀ b ∈ fiber K f y q, a ≠ b → δ < dist (v (q,a)) (v (q,b)) := by
  obtain ⟨s,_,δ,hd,hδ⟩ := h.continue_list ha hr
  refine ⟨δ,hd,?_⟩
  filter_upwards [hδ] with q hq
  obtain ⟨list,reg,_⟩ := hq
  obtain ⟨a,b,c,d⟩ := list.count hd
  refine ⟨a,b,c,d,fun a hm => ⟨(list.all a hm).1,(list.all a hm).2,reg a hm⟩,?_⟩
  rw [list.exact_range]
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
  exact list.apart i j (fun he => ne (he ▸ rfl))

end
end StructureCompetition.Transition45
