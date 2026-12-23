module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Basic

/-! Stability on a compact region, allowing empty fibers and arbitrary moving parameters. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]
    [T1Space Y] {p : P} {K : Set X} {I : Type*} {f : P × X → Y} {y : Y}
    {x : I → X} {s : I → P → X}

/-- Local information along a fixed compact fiber controls every nearby solution. -/
theorem compact_fiber (hc : IsCompact K) (hf : ∀ a ∈ K, ContinuousAt f (p,a))
    {R : P → X → Prop}
    (ok : ∀ a ∈ K, f (p,a) = y → ∀ᶠ z in 𝓝 (p,a), f z = y → R z.1 z.2) :
    ∀ᶠ q in 𝓝 p, ∀ b ∈ K, f (q,b) = y → R q b := by
  apply hc.eventually_forall_of_forall_eventually
  intro a ha
  by_cases h : f (p,a) = y
  · exact ok a ha h
  exact ((hf a ha).eventually_ne h).mono fun _ ne h => (ne h).elim

theorem empty_fiber (hc : IsCompact K) (hf : ∀ a ∈ K, ContinuousAt f (p,a))
    (none : ∀ a ∈ K, f (p,a) ≠ y) :
    ∀ᶠ q in 𝓝 p, ∀ b ∈ K, f (q,b) ≠ y :=
  compact_fiber (R := fun _ _ => False) hc hf fun a ha h => (none a ha h).elim

/-- Around each central zero, a single branch accounts for all nearby zeros. -/
theorem no_extra (hc : IsCompact K) (hf : ∀ a ∈ K, ContinuousAt f (p,a))
    (all : ∀ a ∈ K, f (p,a) = y → ∃ i, x i = a)
    (only : ∀ i, ∀ᶠ z in 𝓝 (p,x i), f z = y → s i z.1 = z.2) :
    ∀ᶠ q in 𝓝 p, ∀ b ∈ K, f (q,b) = y → ∃ i, s i q = b := by
  refine compact_fiber hc hf ?_
  intro a ha h
  obtain ⟨i,rfl⟩ := all a ha h
  exact (only i).mono fun _ h h' => ⟨i,h h'⟩

end
end StructureCompetition.Transition45
