module

public import RA18.SparseIndexThree
public import RA18.UnitPair

/-! At the six-label test, an unsuccessful complement of a winning
triple has a negative direction and a plane of strict gains. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {A : Frame 6 3} {w : Fin 6 → ℝ} {I : Finset (Fin 6)}

theorem Side.positive_plane (ha : Side A w) (hc : I.card = 3) (hi : Wins A w I)
    (hj : ¬ Wins A w Iᶜ) :
    ∃ i ∈ I, ∀ x, x ≠ 0 → (A *ᵥ x) i = 0 → 0 < gap A w Iᶜ x :=
  Index.complement_plane_of_enters (by rw [Fintype.card_fin]) hc (ha.enters I hc hi) hj

theorem Side.complement_inertia (ha : Side A w) (hc : I.card = 3) (hi : Wins A w I) :
    Wins A w Iᶜ ∨
      (∃ z, gap A w Iᶜ z < 0) ∧
      ∃ x y : Fin 3 → ℝ, x ≠ 0 ∧ y ≠ 0 ∧ x ⬝ᵥ y = 0 ∧
        ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 → 0 < gap A w Iᶜ (a • x + b • y) := by
  by_cases hj : Wins A w Iᶜ
  · exact Or.inl hj
  obtain ⟨_,_,hp⟩ := ha.positive_plane hc hi hj
  unfold Wins at hj
  push Not at hj
  obtain ⟨z,hz⟩ := hj
  exact Or.inr ⟨⟨z,sub_neg.mpr hz⟩,Index.strict_plane_vectors hp⟩

end RA18.Weight
