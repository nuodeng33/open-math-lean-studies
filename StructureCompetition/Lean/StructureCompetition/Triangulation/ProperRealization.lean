module

public import StructureCompetition.Triangulation.Induction
public import StructureCompetition.Intrinsic.MarkProvider

/-! Proper realization and homotopies for all finite-dimensional semialgebraic parameter spaces. -/
@[expose] public section
namespace StructureCompetition.Triangulation
open Set Filter Topology RealProjection SemiGeometry Intrinsic.Marked
noncomputable section
open scoped Classical

open Intrinsic Module

variable {P E Y : Type} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {e : P → E} {f : P → Y} {M R : Set P} {L : Set Y}

theorem bounded_provider (P : Type) [TopologicalSpace P] (n : ℕ) : BoundedProvider P n :=
  bounded_of_mark P n (canMark (Model n))

theorem compatible (he : IsEmbedding e)
    (hp : Semi (fun x => x ∈ range e)) (hm : Semi (fun x => x ∈ e '' M))
    (hr : Semi (fun x => x ∈ e '' R)) :
    ∃ (V : Type) (_ : Fintype V) (_ : PartialOrder V), Nonempty (BalancedChart e M R V) :=
  Reduction.balanced_of_bounded he hp hm hr
    (fun ha h₁ h₂ h₃ h₄ => bounded_provider P (finrank ℝ E) ha h₁ h₂ h₃ h₄)

/-- PROPER-CORE, arbitrary open restriction. Only its relative neighborhoods are used. -/
theorem proper_realization (he : IsEmbedding e)
    (hg : Semi (fun z => z ∈ Diagram e f)) (hm : Semi (fun x => x ∈ e '' M))
    (ht : Semi (fun y => y ∈ L)) (hL : IsClosed L)
    (hc : ContinuousOn f M) (maps : MapsTo f M L)
    (hp : ∀ x ∈ M, ∀ U ∈ 𝓝 x, f '' (U ∩ M) ∈ 𝓝[L] (f x)) :
    ∃ (ι : Type) (_ : Finite ι) (c : HeightRule P ι) (N : ℕ), 0 < N ∧
      ∀ k ≥ N, PositiveModel e f M L c k :=
  proper_of_bounded (bounded_provider P _) he hg hm ht hL hc maps hp

/-- PROPER-CORE on the original graph. One presentation realizes both menu
minima and all three semialgebraic homotopy equivalences simultaneously. -/
theorem proper_minimum_and_homotopies (he : IsEmbedding e)
    (hg : Semi (fun z => z ∈ Diagram e f)) (hc : Continuous f) :
    ∃ (ι : Type) (_ : Finite ι) (c : HeightRule P ι) (N : ℕ), 0 < N ∧
      ∀ k ≥ N, FullModel e f c k :=
  full_of_bounded (bounded_provider P _) he hg hc

end
end StructureCompetition.Triangulation
