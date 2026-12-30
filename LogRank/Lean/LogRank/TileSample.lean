module

public import LogRank.TileSampleLoss

/-! Apply the Euclidean sample bounds to any independent family in a
subspace with a uniform charge for lost dimensions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Tile
open Finset Module
open scoped Classical

variable {X : Type} [Fintype X] {τ : ℝ} {n : ℕ}
  {V : Submodule ℝ (EuclideanSpace ℝ X)}

theorem sample_family (hV : Mail.Sturdy V τ) (hτ : 0 < τ)
    (b : Fin n → EuclideanSpace ℝ X) (hb : LinearIndependent ℝ b)
    (hv : ∀ j, b j ∈ V) :
    let P := Submodule.span ℝ (Set.range b)
    let z := sample P
    (∀ i j, inner ℝ (z i : EuclideanSpace ℝ X) (b j) = b j i) ∧
    (∑ i, ‖z i‖^2) = (n:ℝ) ∧
    ∀ S : Finset X, S.Nonempty →
      τ * ((n:ℝ) - finrank ℝ (Submodule.span ℝ
        (Set.image2 (· - ·) (z '' (S : Set X)) (z '' (S : Set X)))) - 1) ≤
          Real.log (Fintype.card X:ℝ) - Real.log (S.card:ℝ) := by
  intro P z
  have hP : P ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact hv j
  have hd : finrank ℝ P = n := (finrank_span_eq_card hb).trans (Fintype.card_fin _)
  refine ⟨fun i j => sample_inner P i (b j) (Submodule.subset_span (Set.mem_range_self j)),
    (sample_sq P).trans (congrArg Nat.cast hd),?_⟩
  intro S hs
  have h := sample_loss hV hτ.le hP hs
  rw [hd] at h
  exact h

end LogRank.Tile
