module

public import StructureCompetition.Transition45.Moving

/-! Fixed compact boxes under simultaneous analytic changes in all target coordinates and all table entries. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
variable {I S : Type*} [Finite I] [MetricSpace S] {p : P} {K : Set X} {f : P × X → Y}
    {y : Y} {v : P × X → S} {G : Set (P × X)} {x : I → X}

def forget (z : (P × Y) × X) := (z.1.1,z.2)

omit [NormedSpace ℝ P] [CompleteSpace P] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedSpace ℝ Y] [CompleteSpace Y] [Finite I] in
theorem Central.moving (h : Central K f y v G p x) :
    Central K (residual f) 0 (v ∘ forget) (forget ⁻¹' G) (p,y) x := by
  have ht (a : X) : Tendsto forget (𝓝 ((p,y),a)) (𝓝 (p,a)) :=
    (continuous_fst.fst.prodMk continuous_snd).continuousAt
  refine ⟨h.compact,?_,fun a ha he => h.complete a ha ((residual_iff _).mp he),
    fun i => (residual_iff _).mpr (h.roots i),h.inside,fun i => ht _ (h.guard i),
    fun i => (h.continuous i).tendsto.comp (ht _),h.separate⟩
  intro a ha
  exact ((h.cont a ha).tendsto.comp (ht a)).sub continuousAt_fst.snd

theorem Central.targets (h : Central K f y v G p x)
    (ha : ∀ i, AnalyticAt ℝ f (p,x i)) (hr : ∀ i, Regular f (p,x i)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ z in 𝓝 (p,y),
      (fiber K f z.2 z.1).Finite ∧ (shapes K f z.2 v z.1).Finite ∧
      (fiber K f z.2 z.1).ncard = Nat.card I ∧ (shapes K f z.2 v z.1).ncard = Nat.card I ∧
      (∀ a ∈ fiber K f z.2 z.1, a ∈ interior K ∧ (z.1,a) ∈ G ∧ Regular f (z.1,a)) ∧
      ∀ a ∈ fiber K f z.2 z.1, ∀ b ∈ fiber K f z.2 z.1,
        a ≠ b → δ < dist (v (z.1,a)) (v (z.1,b)) := by
  have near : ∀ᶠ z in 𝓝 (p,y), ∀ a ∈ K, residual f (z,a) = 0 → Regular f (z.1,a) := by
    refine compact_fiber h.compact h.moving.cont ?_
    intro a ha' root
    obtain ⟨i,rfl⟩ := h.moving.complete _ ha' root
    have ht : Tendsto forget (𝓝 ((p,y),x i)) (𝓝 (p,x i)) :=
      (continuous_fst.fst.prodMk continuous_snd).continuousAt
    exact (ht.eventually ((hr i).near (ha i))).mono fun _ h _ => h
  obtain ⟨δ,pos,ok⟩ := h.moving.counts (fun i => residual_analytic (ha i) y)
    (fun i => (residual_regular (ha i)).mpr (hr i))
  refine ⟨δ,pos,?_⟩
  filter_upwards [ok,near] with z hz reg
  rcases z with ⟨q,t⟩
  obtain ⟨a,b,c,d,e,g⟩ := hz
  simp only [shapes,residual_fiber] at a b c d e g
  exact ⟨a,b,c,d,fun x hx => ⟨(e x hx).1,(e x hx).2.1,reg x hx.1 ((residual_iff _).mpr hx.2)⟩,g⟩

end
end StructureCompetition.Transition45
