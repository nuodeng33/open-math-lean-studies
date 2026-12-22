module

public import Mathlib.Topology.ContinuousOn

/-!
# Open Locus and Robust Locus (§2 of `INTRINSIC.md`)

Defines pointwise openness into `L = closure (range f)`:
- `IsOpenAtInTarget f p`
- `openLocus f` (`O_f`)
- `robustLocus f` (`R_f = interior O_f`)
and proves that `R_f` is the largest open subset of `P` on which `f` to `L` is an open map.
-/

@[expose] public section

namespace StructureCompetition

variable {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]

/-- Pointwise openness of `f : P → X` into `L = closure (Set.range f)`:
every neighborhood of `p` maps onto a relative neighborhood of `f p` in `L`. -/
def IsOpenAtInTarget (f : P → X) (p : P) : Prop :=
  ∀ U ∈ nhds p, f '' U ∈ nhdsWithin (f p) (closure (Set.range f))

/-- The open locus `O_f = {p | f is open at p}`. -/
def openLocus (f : P → X) : Set P :=
  { p | IsOpenAtInTarget f p }

/-- The robust open locus `R_f = interior O_f`. -/
def robustLocus (f : P → X) : Set P :=
  interior (openLocus f)

lemma isOpen_robustLocus (f : P → X) : IsOpen (robustLocus f) :=
  isOpen_interior

lemma robustLocus_subset_openLocus (f : P → X) : robustLocus f ⊆ openLocus f :=
  interior_subset

/-- The map `f` restricted to `U ⊆ P` and codomain-restricted to `L = closure (Set.range f)`. -/
def restrictToTarget (f : P → X) (U : Set P) (p : U) : closure (Set.range f) :=
  ⟨f p.1, subset_closure (Set.mem_range_self p.1)⟩

/-- `R_f` is an open subset on which `f` viewed as a map to `L = closure (range f)` is open. -/
theorem isOpenMap_restrictToTarget_robustLocus (f : P → X) :
    IsOpenMap (restrictToTarget f (robustLocus f)) := by
  intro V hV
  rw [isOpen_iff_mem_nhds]
  rintro ⟨y, hyL⟩ ⟨⟨p, hpR⟩, hpV, hfp⟩
  have hU_open : IsOpen (Subtype.val '' V : Set P) :=
    (isOpen_robustLocus f).isOpenMap_subtypeVal V hV
  have hU_nhds : (Subtype.val '' V : Set P) ∈ nhds p :=
    hU_open.mem_nhds ⟨⟨p, hpR⟩, hpV, rfl⟩
  have hpO : p ∈ openLocus f := robustLocus_subset_openLocus f hpR
  have hnbhd : f '' (Subtype.val '' V : Set P) ∈ nhdsWithin (f p) (closure (Set.range f)) :=
    hpO _ hU_nhds
  rw [nhds_subtype_eq_comap]
  have hfp_val : y = f p := (congrArg Subtype.val hfp).symm
  subst hfp_val
  rw [Filter.mem_comap]
  rw [mem_nhdsWithin] at hnbhd
  obtain ⟨W, hW_open, hfpW, hWL⟩ := hnbhd
  refine ⟨W, hW_open.mem_nhds hfpW, ?_⟩
  rintro ⟨z, hzL⟩ hzW
  have hz_im : z ∈ f '' (Subtype.val '' V : Set P) := hWL ⟨hzW, hzL⟩
  obtain ⟨q, ⟨⟨q', hq'R⟩, hq'V, rfl⟩, hfq⟩ := hz_im
  exact ⟨⟨q', hq'R⟩, hq'V, Subtype.ext hfq⟩

/-- `R_f` is the largest open subset of `P` on which `f` to `L` is an open map. -/
theorem subset_robustLocus_of_isOpen_isOpenMap (f : P → X) {U : Set P} (hU : IsOpen U)
    (hopen : IsOpenMap (restrictToTarget f U)) : U ⊆ robustLocus f := by
  apply interior_maximal _ hU
  intro p hpU V hV
  have hV_sub : (Subtype.val ⁻¹' V : Set U) ∈ nhds (⟨p, hpU⟩ : U) :=
    continuous_subtypeVal.continuousAt hV
  obtain ⟨W, hW_sub, hW_open, hpW⟩ := mem_nhds_iff.mp hV_sub
  have him_open : IsOpen (restrictToTarget f U '' W) := hopen W hW_open
  rw [isOpen_induced_iff] at him_open
  obtain ⟨G, hG_open, hG_eq⟩ := him_open
  rw [mem_nhdsWithin]
  refine ⟨G, hG_open, ?_, ?_⟩
  · have : restrictToTarget f U ⟨p, hpU⟩ ∈ restrictToTarget f U '' W := ⟨⟨p, hpU⟩, hpW, rfl⟩
    rw [← hG_eq] at this
    exact this
  · rintro z ⟨hzG, hzL⟩
    have hz_mem : (⟨z, hzL⟩ : closure (Set.range f)) ∈ restrictToTarget f U '' W := by
      rw [← hG_eq]
      exact hzG
    obtain ⟨⟨q, hqU⟩, hqW, hfq⟩ := hz_mem
    exact ⟨q, hW_sub hqW, congrArg Subtype.val hfq⟩

end StructureCompetition
