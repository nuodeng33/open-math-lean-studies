module

public import StructureCompetition.Triangulation.RelativeSemi
public import StructureCompetition.Intrinsic.RelativeMinimum

/-! PROPER-CORE for every fixed closed semialgebraic target, with no dimension or triangulation hypothesis on the fibers. -/
@[expose] public section
namespace StructureCompetition.Triangulation
open Set Filter Topology RealProjection SemiGeometry Intrinsic.Marked
noncomputable section
open scoped Classical

open Intrinsic.Relative

variable {P E Y : Type} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [FiniteDimensional ℝ Y] {e : P → E} {f : P → Y} {L : Set Y}

/-- The maximal open restriction is definable even if no such restriction was
provided with the input. The target may strictly contain the closed image. -/
theorem proper_fixed_target (he : IsEmbedding e)
    (hg : Semi (fun z => z ∈ Diagram e f)) (hc : Continuous f)
    (ht : Semi (fun y => y ∈ L)) (hL : IsClosed L) (hf : MapsTo f univ L) :
    ∃ M : Set P, Largest f L M ∧ Semi (fun x => x ∈ e '' M) ∧
      ∃ (ι : Type) (_ : Finite ι) (c : Intrinsic.HeightRule P ι) (N : ℕ), 0 < N ∧
        ∀ k ≥ N, FixedHomotopy e f L M c k := by
  obtain ⟨M,h,hm,hr⟩ := relative_open_sets he hg ht hL hc hf
  exact ⟨M,h,hm,homotopy_of_bounded (bounded_provider P _) he hg hc ht hL hf hm hr h⟩

theorem proper_largest {M : Set P} (he : IsEmbedding e)
    (hg : Semi (fun z => z ∈ Diagram e f)) (hc : Continuous f)
    (ht : Semi (fun y => y ∈ L)) (hL : IsClosed L) (hf : MapsTo f univ L) (h : Largest f L M) :
    ∃ (ι : Type) (_ : Finite ι) (c : Intrinsic.HeightRule P ι) (N : ℕ), 0 < N ∧
      ∀ k ≥ N, FixedHomotopy e f L M c k := by
  obtain ⟨S,hS,_,done⟩ := proper_fixed_target he hg hc ht hL hf
  rwa [← Subset.antisymm (h.2 S hS.1) (hS.2 M h.1)]

end
end StructureCompetition.Triangulation
