module

public import StructureCompetition.Intrinsic.PositiveOpen

/-! Paired exact output sets give equal menu errors measured in every real norm. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Contact
variable {P Q Y X : Type} [TopologicalSpace P] [TopologicalSpace Q]
  [PseudoMetricSpace X] {q : Q → P} {A : Set Q} {M : Set P}

theorem Matches.measured (h : Matches q A M) (g : P → X) (K : Set X) :
    (∀ j, W (fun a => (g ∘ q) '' part A a) K j = W (fun b => g '' part M b) K j) ∧
      W_inf (fun a => (g ∘ q) '' part A a) K = W_inf (fun b => g '' part M b) K := by
  obtain ⟨b,hb⟩ := h
  exact move_all b (fun i => by rw [Set.image_comp,hb]) K

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {e : P → E} {f : P → Y} {k : ℕ} {c : HeightRule P ι}

theorem all_norms (h : AttainsProper e f c k) (N : RealNorm Y) (K : Set (WithNorm N)) :
    let q := c.project k
    let g := WithNorm.ofX N ∘ f
    let SR := fun a => (g ∘ q) '' componentSet (f ∘ q) a
    let SM := fun a => (g ∘ q) '' stableComponentSet (f ∘ q) a
    let base := fun b => g '' stableComponentSet f b
    (∀ j, W SR K j = W base K j ∧ W SM K j = W base K j) ∧
      W_inf SR K = W_inf base K ∧ W_inf SM K = W_inf base K := by
  intro q g SR SM base
  have hr := h.robust_parts.measured g K
  have hs := h.stable_parts.measured g K
  simp only [SR,part_robust]
  exact ⟨fun j => ⟨hr.1 j,hs.1 j⟩,hr.2,hs.2⟩

end Contact

end
end StructureCompetition.Intrinsic
