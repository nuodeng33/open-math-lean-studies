module

public import StructureCompetition.Intrinsic.FixedHomotopy
public import StructureCompetition.Intrinsic.BoundedProvider

/-! The three projection equivalences relative to any closed target from bounded compatible charts. -/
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
namespace Relative

theorem homotopy_of_bounded (hb : BoundedProvider P (Module.finrank ℝ E)) (he : IsEmbedding e)
    (hg : Semi (fun z => z ∈ Diagram e f)) (hc : Continuous f)
    (ht : Semi (fun y => y ∈ L)) (hL : IsClosed L) (hf : MapsTo f univ L)
    (hm : Semi (fun x => x ∈ e '' M)) (hr : Semi (fun x => x ∈ e '' Robust f L))
    (h : Largest f L M) :
    ∃ (ι : Type) (_ : Finite ι) (c : HeightRule P ι) (N : ℕ), 0 < N ∧
      ∀ k ≥ N, FixedHomotopy e f L M c k := by
  obtain ⟨V,_,_,⟨d⟩⟩ := Reduction.balanced_of_bounded he (semi_parameter hg) hm hr
    (fun ha h₁ h₂ h₃ h₄ => hb ha h₁ h₂ h₃ h₄)
  exact homotopy_of_chart d he hg hc ht hL hf hm hr h

end Relative

end
end StructureCompetition.Intrinsic
