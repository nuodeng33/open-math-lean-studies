module

public import StructureCompetition.Transition45.Counts

/-! An exhaustive finite list continues without entry through the boundary, subject to open guards. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]
    [T1Space Y] {p : P} {K : Set X} {I : Type*} {f : P × X → Y} {y : Y}
    {x : I → X} {s : I → P → X}
variable {S : Type*} [MetricSpace S] {v : P × X → S} {G : Set (P × X)}

structure Central (K : Set X) (f : P × X → Y) (y : Y) (v : P × X → S)
    (G : Set (P × X)) (p : P) (x : I → X) : Prop where
  compact : IsCompact K
  cont : ∀ a ∈ K, ContinuousAt f (p,a)
  complete : ∀ a ∈ K, f (p,a) = y → ∃ i, x i = a
  roots : ∀ i, f (p,x i) = y
  inside : ∀ i, x i ∈ interior K
  guard : ∀ i, G ∈ 𝓝 (p,x i)
  continuous : ∀ i, ContinuousAt v (p,x i)
  separate : Function.Injective fun i => v (p,x i)

structure Branch (f : P × X → Y) (y : Y) (p : P) (a : X) (u : P → X) : Prop where
  start : u p = a
  cont : ContinuousAt u p
  solves : ∀ᶠ q in 𝓝 p, f (q,u q) = y
  unique : ∀ᶠ z in 𝓝 (p,a), f z = y → u z.1 = z.2

omit [TopologicalSpace Y] [T1Space Y] in
theorem Branch.graph {u : P → X} {a : X} (h : Branch f y p a u) :
    Tendsto (fun q => (q,u q)) (𝓝 p) (𝓝 (p,a)) := by
  rw [← h.start]
  exact tendsto_id.prodMk_nhds h.cont

theorem Central.stable [Finite I] (h : Central K f y v G p x)
    (b : ∀ i, Branch f y p (x i) (s i)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ q in 𝓝 p, ListAt K f y v G δ q (fun i => s i q) := by
  let w := fun i q => v (q,s i q)
  have hv (i : I) : ContinuousAt (w i) p := by
    change Tendsto (fun q => v (q,s i q)) (𝓝 p) (𝓝 (v (p,s i p)))
    rw [(b i).start]
    exact (h.continuous i).tendsto.comp (b i).graph
  have hi : Function.Injective (fun i => w i p) := by
    simpa only [w,fun i => (b i).start] using h.separate
  obtain ⟨δ,pos,apart⟩ := separated_near hv hi
  have ok : ∀ᶠ q in 𝓝 p, ∀ i, s i q ∈ interior K ∧ f (q,s i q) = y ∧ (q,s i q) ∈ G := by
    refine eventually_all.mpr fun i => ?_
    have inside := isOpen_interior.mem_nhds (h.inside i)
    rw [← (b i).start] at inside
    exact ((b i).cont.eventually inside).and ((b i).solves.and ((b i).graph.eventually (h.guard i)))
  refine ⟨δ,pos,?_⟩
  filter_upwards [ok,apart,no_extra h.compact h.cont h.complete (fun i => (b i).unique)]
    with q good sep all
  refine ⟨?_,fun i => (good i).1,fun i => (good i).2.2,sep⟩
  ext a
  refine ⟨fun ha => all a ha.1 ha.2,?_⟩
  rintro ⟨i,rfl⟩
  exact ⟨interior_subset (good i).1,(good i).2.1⟩

end
end StructureCompetition.Transition45
