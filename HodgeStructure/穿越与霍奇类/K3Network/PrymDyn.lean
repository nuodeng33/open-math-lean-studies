import PrymTurn

namespace KSPrym

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
variable {N : V →ₗ[R] V}

theorem jump_on_pair (θ : R) (nil : ∀ z, N (N z) = 0) (v : V) :
    jump θ N (-(θ • N v)) (N v) = (θ-1) • N v := by
  unfold jump
  rw [map_neg, map_smul, nil, smul_zero, neg_zero, sub_zero]

theorem pair_eigen (θ : R) (nil : ∀ z, N (N z) = 0) (v : V) :
    moved θ N (-(θ • N v)) (N v) = (θ • (-(θ • N v)), θ • N v) := by
  rw [conjugacy, jump_on_pair θ nil]
  congr 1 <;> module

theorem full_turn (θ : R) (nil : ∀ z, N (N z) = 0) (x y : V) :
    (moved θ N x (N y)).1 + θ • (moved θ N x (N y)).2 = x + θ • N y ∧
    ∃ v, moved θ N x (N y) = (x - θ • N v, N y + N v) ∧
      moved θ N (-(θ • N v)) (N v) = (θ • (-(θ • N v)), θ • N v) := by
  refine ⟨preserved _ _ _ _, (θ-1) • y - x, ?_, pair_eigen θ nil _⟩
  rw [conjugacy, jump_image]

end KSPrym