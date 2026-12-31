import TorsorLift

namespace TorsorSpace

variable {A : Type} [AddCommGroup A] {Γ G : Type} [Group Γ] [Group G]

theorem geometric_size (H : AddSubgroup A) (n : ℕ) (hn : n ≠ 0)
    (hz : ∀ x : A, n • x = 0)
    (layers : ∀ p : ℕ, ∀ hp : p.Prime, p ∣ n →
      @Layer A _ H p ⟨hp⟩ (Fin 28) (Fin 30) Γ G _ _ _ _) :
    H = ⊤ := all_levels H n hn hz layers

theorem rank_data :
    2 * 14 = (28 : ℕ) ∧
    28 * 30 = (840 : ℕ) ∧
    28 * 21 = (588 : ℕ) ∧
    21 + 9 = (30 : ℕ) ∧
    (3^20 - 1) / 2 % 2 = (0 : ℕ) ∧
    3^20 % 2 = (1 : ℕ) ∧
    (3^21-1) / 2 = (5230176601 : ℕ) := by decide +kernel

end TorsorSpace
