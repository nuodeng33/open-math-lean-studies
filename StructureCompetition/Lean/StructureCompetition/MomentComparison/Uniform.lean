module

public import StructureCompetition.MomentComparison.Weighted

/-! Uniform finite cost at every positive accuracy, even for generation on a nonclosed test set. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

variable {A : Family E F} {T : Set F} {p : F} {ε δ C D : ℝ}

theorem goodData.mono (h : goodData A p ε C) (hδ : ε ≤ δ) (hc : C ≤ D) :
    goodData A p δ D := by
  obtain ⟨Y,hy,he,hc'⟩ := h
  exact ⟨Y,hy,he.trans_le hδ,hc'.trans hc⟩

theorem Tests.mono (h : Tests A T ε C) (hδ : ε ≤ δ) (hc : C ≤ D) : Tests A T δ D :=
  fun p hp => (h p hp).mono hδ hc

theorem open_good (A : Family E F) (ε C : ℝ) : IsOpen {p | goodData A p ε C} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨Y,hy,he,hc⟩
  have ho : IsOpen {q | nuclear (atom q-Y.1) + Y.2.1 < ε} :=
    isOpen_lt ((nuclear_continuous.comp (atom_continuous.sub continuous_const)).add
      continuous_const) continuous_const
  exact Filter.mem_of_superset (ho.mem_nhds he) fun q hq => ⟨Y,hy,hq,hc⟩

theorem Generates.on_closure (h : Generates A T) : Generates A (closure T) := by
  intro p hp ε he
  have ho : IsOpen {q | nuclear (atom p - atom q) < ε/2} :=
    isOpen_lt (nuclear_continuous.comp (continuous_const.sub atom_continuous)) continuous_const
  have hzero : nuclear (atom p - atom p) < ε/2 := by
    rw [sub_self,nuclear_eq_zero.mpr rfl]
    positivity
  obtain ⟨q,hq',hq⟩ := _root_.mem_closure_iff.mp hp _ ho hzero
  obtain ⟨C,Y,hy,he',hc⟩ := h q hq (ε/2) (by positivity)
  refine ⟨C,Y,hy,?_,hc⟩
  change nuclear (atom p - atom q) < ε/2 at hq'
  have ht := nuclear_add (atom p-atom q) (atom q-Y.1)
  rw [sub_add_sub_cancel] at ht
  linarith

theorem Generates.uniform (h : Generates A T) (ht : T ⊆ sphere 0 1) (he : 0 < ε) :
    ∃ C ≥ (1:ℝ), Tests A (closure T) ε C := by
  let V := fun C : ℝ => {p | goodData A p ε C}
  have hcov : closure T ⊆ ⋃ c, V c := fun x hx =>
    Set.mem_iUnion.mpr (h.on_closure x hx ε he)
  have hd : Directed (fun s t => s ⊆ t) V := by
    intro i j
    exact ⟨max i j,fun x hx => goodData.mono hx le_rfl (le_max_left _ _),
      fun x hx => goodData.mono hx le_rfl (le_max_right _ _)⟩
  obtain ⟨c,hc⟩ := ((isCompact_sphere _ _).closure_of_subset ht).elim_directed_cover
    V (open_good _ _) hcov hd
  exact ⟨max 1 c,le_max_left _ _,fun p hp => goodData.mono (hc hp) le_rfl (le_max_right _ _)⟩

theorem Generates.uniform_on (h : Generates A T) (ht : T ⊆ sphere 0 1) (he : 0 < ε) :
    ∃ C ≥ (1:ℝ), Tests A T ε C := by
  obtain ⟨c,hc,hy⟩ := h.uniform ht he
  exact ⟨c,hc,fun x hx => hy _ (subset_closure hx)⟩

end

end StructureCompetition.MomentComparison
