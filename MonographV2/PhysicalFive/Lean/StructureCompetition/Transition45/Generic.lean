module

public import StructureCompetition.Transition45.Regions
public import Mathlib.Analysis.Analytic.Uniqueness

/-! Relative open dense conditions on a chamber, including finite simultaneous tests. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P I : Type*} [TopologicalSpace P] {U : Set P} {f g : P → Prop}

structure Generic (U : Set P) (f : P → Prop) : Prop where
  near : ∀ x ∈ U, f x → ∀ᶠ y in 𝓝 x, f y
  often : ∀ x ∈ U, ∃ᶠ y in 𝓝 x, f y

theorem Generic.trivial (h : ∀ x, f x) : Generic U f :=
  ⟨fun _ _ _ => Eventually.of_forall h,fun _ _ => (Eventually.of_forall h).frequently⟩

theorem Generic.open_dense (h : Generic U f) (ho : IsOpen U) :
    IsOpen {x ∈ U | f x} ∧ U ⊆ closure {x ∈ U | f x} := by
  constructor
  · apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hx,yes⟩
    exact inter_mem (ho.mem_nhds hx) (h.near x hx yes)
  intro x hx
  exact mem_closure_iff_frequently.mpr ((h.often _ hx).and_eventually
    (ho.eventually_mem hx) |>.mono fun _ h => ⟨h.2,h.1⟩)

theorem Generic.and (ho : IsOpen U) (h : Generic U f) (k : Generic U g) :
    Generic U (fun x => f x ∧ g x) := by
  refine ⟨fun x hx a => (h.near _ hx a.1).and (k.near _ hx a.2),?_⟩
  intro x hx no
  have hn := eventually_eventually_nhds.mpr no
  obtain ⟨y,hy,hu,failed⟩ := ((h.often x hx).and_eventually
    ((ho.eventually_mem hx).and hn)).exists
  obtain ⟨z,hz,yes,contra⟩ := ((k.often y hu).and_eventually ((h.near y hu hy).and failed)).exists
  exact contra ⟨yes,hz⟩

theorem Generic.all [Finite I] (ho : IsOpen U) {v : I → P → Prop}
    (h : ∀ i, Generic U (v i)) : Generic U (fun x => ∀ i, v i x) := by
  classical
  let _ := Fintype.ofFinite I
  have full (A : Finset I) : Generic U (fun x => ∀ i ∈ A, v i x) := by
    induction A using Finset.induction_on with
    | empty => exact Generic.trivial (by simp)
    | insert i A _ ih =>
      simpa only [Finset.forall_mem_insert] using (h i).and ho ih
  simpa using full Finset.univ

end
end StructureCompetition.Transition45
