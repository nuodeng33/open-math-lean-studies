module

public import StructureCompetition.Intrinsic.RelativeLargest

/-! Projection of all components onto the original components with equality of actual output sets. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Relative
open RealProjection SemiGeometry Geometric
variable {P Q Y : Type} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace Y]
  {f : P → Y} {q : Q → P} {L : Set Y} {M : Set P} {S : Set Q}
  {ι : Type} {c : HeightRule P ι} {k : ℕ}

open Contact

def ExactOutputs (q : Q → P) (f : P → Y) (A : Set Q) (M : Set P) :=
  ∃ b : ConnectedComponents A ≃ ConnectedComponents M, ∀ i,
    q '' part A i = part M (b i) ∧ (f ∘ q) '' part A i = f '' part M (b i)

omit [TopologicalSpace Y] in
lemma exact_outputs {A : Set Q} (h : Matches q A M) (f : P → Y) :
    ExactOutputs q f A M := by
  obtain ⟨b,hb⟩ := h
  exact ⟨b,fun i => ⟨hb i,by rw [Set.image_comp,hb]⟩⟩

theorem three_outputs [Finite ι] (h : Largest f L M) (hl : c.Lifts k f L) (eq : c.domain = M)
    (compare : ∀ A : Set (c.space k), c.positive k ⊆ A → A ⊆ c.project k ⁻¹' M →
      Matches (c.project k) A M) :
    ExactOutputs (c.project k) f (c.positive k) M ∧
    ExactOutputs (c.project k) f (Robust (f ∘ c.project k) L) M ∧
    ExactOutputs (c.project k) f (c.project k ⁻¹' M) M := by
  have lo := positive_robust hl
  have hi := (largest_upstairs h hl eq).robust
  have full := lo.trans hi
  exact ⟨exact_outputs (compare _ Subset.rfl full) _,
    exact_outputs (compare _ lo hi) _,exact_outputs (compare _ full Subset.rfl) _⟩

end Relative

end
end StructureCompetition.Intrinsic
