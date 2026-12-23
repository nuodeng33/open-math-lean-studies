module

public import StructureCompetition.Intrinsic.FullModel
public import StructureCompetition.Intrinsic.BoundedReduction

/-! The bounded chart input suffices for both conclusions on unbounded parameter spaces. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

open RealProjection SemiGeometry
variable {P ι : Type} [TopologicalSpace P] {E Y : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {e : P → E} {f : P → Y}
  {M : Set P} {L : Set Y}
open Module

def BoundedProvider (P : Type) [TopologicalSpace P] (n : ℕ) :=
  ∀ {a : P → Model n} {S T : Set P}, IsEmbedding a → Semi (fun x => x ∈ range a) →
    Semi (fun x => x ∈ a '' S) → Semi (fun x => x ∈ a '' T) →
    Bornology.IsBounded (range a) →
      ∃ (V : Type) (_ : Fintype V) (_ : PartialOrder V), Nonempty (BalancedChart a S T V)

theorem proper_of_bounded (hb : BoundedProvider P (finrank ℝ E)) (he : IsEmbedding e)
    (hg : Semi (fun z => z ∈ Diagram e f)) (hm : Semi (fun x => x ∈ e '' M))
    (ht : Semi (fun y => y ∈ L)) (hL : IsClosed L)
    (hc : ContinuousOn f M) (maps : MapsTo f M L)
    (hp : ∀ x ∈ M, ∀ U ∈ 𝓝 x, f '' (U ∩ M) ∈ 𝓝[L] (f x)) :
    ∃ (ι : Type) (_ : Finite ι) (c : HeightRule P ι) (N : ℕ), 0 < N ∧
      ∀ k ≥ N, PositiveModel e f M L c k := by
  obtain ⟨V,_,_,⟨d⟩⟩ := Reduction.balanced_of_bounded he (semi_parameter hg) hm hm
    (fun ha h₁ h₂ h₃ h₄ => hb ha h₁ h₂ h₃ h₄)
  exact d.positive_models he hg hm ht hL hc maps hp

theorem full_of_bounded (hb : BoundedProvider P (finrank ℝ E)) (he : IsEmbedding e)
    (hg : Semi (fun z => z ∈ Diagram e f)) (hc : Continuous f) :
    ∃ (ι : Type) (_ : Finite ι) (c : HeightRule P ι) (N : ℕ), 0 < N ∧
      ∀ k ≥ N, FullModel e f c k := by
  obtain ⟨V,_,_,⟨d⟩⟩ := Reduction.balanced_of_bounded he (semi_parameter hg)
    (stable_semi he hg) (semi_robust he hg)
    (fun ha h₁ h₂ h₃ h₄ => hb ha h₁ h₂ h₃ h₄)
  exact d.full_models he hg hc

end
end StructureCompetition.Intrinsic
