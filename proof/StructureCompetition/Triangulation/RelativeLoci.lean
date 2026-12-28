module

public import StructureCompetition.Triangulation.Definitions
public import StructureCompetition.Intrinsic.RelativeTarget
public import StructureCompetition.SemiGeometry.StableSets

/-! For a larger fixed target only the relative interior of the attainable closure can support local lifts. -/
@[expose] public section
namespace StructureCompetition.Triangulation
open Set Filter Topology RealProjection SemiGeometry Intrinsic.Marked
noncomputable section
open scoped Classical

open Intrinsic.Relative

variable {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y]
  {f : P → Y} {L : Set Y} {S : Set P}

def activePart (f : P → Y) (L : Set Y) := f ⁻¹' (closure (L \ closure (range f)))ᶜ

omit [TopologicalSpace P] in
lemma active_iff (x : P) : x ∈ activePart f L ↔ closure (range f) ∈ 𝓝[L] (f x) := by
  change f x ∉ closure (L \ closure (range f)) ↔ _
  rw [mem_closure_iff_frequently,not_frequently,mem_nhdsWithin_iff_exists_mem_nhds_inter]
  constructor
  · intro h
    exact ⟨(L \ closure (range f))ᶜ,h,fun _ hy => by_contra fun he => hy.1 ⟨hy.2,he⟩⟩
  rintro ⟨u,hu,sub⟩
  exact (eventually_mem_set.mpr hu).mono fun _ h h' => h'.2 (sub ⟨h,h'.1⟩)

lemma active_open (hc : Continuous f) (L : Set Y) : IsOpen (activePart f L) :=
  isClosed_closure.isOpen_compl.preimage hc

omit [TopologicalSpace P] in
lemma target_eq {x : P} (sub : closure (range f) ⊆ L) (hx : x ∈ activePart f L) :
    𝓝[L] (f x) = 𝓝[closure (range f)] (f x) := by
  have e := nhdsWithin_inter_of_mem ((active_iff _).mp hx)
  rwa [Set.inter_eq_self_of_subset_left sub,eq_comm] at e

omit [TopologicalSpace P] in
lemma needed {x : P} {U : Set P} (h : f '' U ∈ 𝓝[L] (f x)) : x ∈ activePart f L :=
  (active_iff x).mpr (mem_of_superset h ((image_subset_range _ _).trans subset_closure))

theorem robust_relative (hc : Continuous f) (sub : closure (range f) ⊆ L) :
    Robust f L = robustLocus f ∩ activePart f L := by
  have eq : OpenAt f L = openLocus f ∩ activePart f L := by
    ext x
    constructor
    · intro hx
      exact ⟨fun U hu => nhdsWithin_mono _ sub (hx U hu),needed (hx univ univ_mem)⟩
    rintro ⟨h,k⟩ U hu
    rw [target_eq sub k]
    exact h U hu
  rw [Robust,eq,interior_inter,(active_open hc L).interior_eq]
  rfl

theorem largest_relative (hc : Continuous f) (sub : closure (range f) ⊆ L) :
    Largest f L (stableCore f ∩ activePart f L) := by
  constructor
  · rintro x ⟨h,k⟩ U hU
    have act : activePart f L ∈ 𝓝 x := (active_open hc L).mem_nhds k
    have step := (mem_glaeserStep_iff f _ x).mp ((glaeserStep_stableCore f).symm.subset h)
    rw [target_eq sub k,inter_comm (stableCore f),← inter_assoc]
    exact step.2 _ (inter_mem hU act)
  intro S hS
  have hp : S ⊆ glaeserStep f S := fun x hx =>
    (mem_glaeserStep_iff f S x).mpr ⟨hx,fun U hU =>
      nhdsWithin_mono _ sub (hS x hx U hU)⟩
  have ht := subset_stableCore_of_isOpenMap f
    ((isOpenMap_restrictToTarget_iff_subset_glaeserStep f S).mpr hp)
  exact fun x hx => ⟨ht hx,needed (hS x hx univ univ_mem)⟩

end
end StructureCompetition.Triangulation
