module

public import StructureCompetition.Transition45.Orthants

/-! Every solution in a strict sign chamber is regular for the original map when the target is free. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
variable {p : P} {Y₀ : Y} {f : P × X → Y} {G : Set ((P × Y) × X)}
    {U : Set X} {W : P × Y → Shape} {D : (P × Y) × X → ℝ}
    {y : Site → X} {b : ∀ i, Tag i → P × Y → X}

omit [CompleteSpace P] [CompleteSpace Y] in
theorem SevenData.branch_limit (h : SevenData (residual f) G D (p,Y₀) y W b)
    (j : Sigma Tag) :
    Tendsto (fun z => (z.1,label b j z)) (𝓝 (p,Y₀)) (𝓝 (p,y j.1)) := by
  have k := h.packet j.1
  rw [← k.through j.2]
  exact continuousAt_fst.prodMk (k.cont j.2)

omit [CompleteSpace P] in
theorem SevenData.regular_near [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (h : SevenData (residual f) G D (p,Y₀) y W b)
    (prog : Program (residual f) G (p,Y₀) U W b)
    (hd : Module.finrank ℝ X = Module.finrank ℝ Y)
    (ha : ∀ i, AnalyticAt ℝ f (p,y i)) :
    ∀ᶠ z in 𝓝 (p,Y₀), ∀ σ, chamber σ (W z) →
      ∀ a ∈ validFiber U (residual f) G z, Regular f (z.1,a) := by
  have near : ∀ᶠ z in 𝓝 (p,Y₀), ∀ j : Sigma Tag, AnalyticAt ℝ f (z.1,label b j z) :=
    eventually_all.mpr fun j => (h.branch_limit j).eventually (ha _).eventually_analyticAt
  unfold Program at prog
  filter_upwards [prog.exhaust,prog.analytic,eventually_eventually_nhds.mpr prog.sound,
    near,h.analytic.eventually_analyticAt] with z eq an sound all wall
  intro σ side
  rw [eq side.clear_all]
  rintro _ ⟨⟨j,hj⟩,rfl⟩
  change visible (active W) z j at hj
  have yes := (side.visible_iff j).mp hj
  have ht : ∀ᶠ q in 𝓝 z, chamber σ (W q) :=
    wall.continuousAt.eventually ((chamber_open σ).mem_nhds side)
  have right : ∀ᶠ q in 𝓝 z, f (q.1,label b j q) = q.2 := by
    filter_upwards [sound,ht] with q hs region
    exact (residual_iff _).mp (hs j ((region.visible_iff j).mpr yes)).2.2
  exact section_regular hd (all j) (an j hj) rfl right

end
end StructureCompetition.Transition45
