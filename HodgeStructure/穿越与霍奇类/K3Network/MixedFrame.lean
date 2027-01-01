import MixedColumn

namespace KSMixed

def shared (R : MatrixCost) (n m : ℕ) (c : ℕ → ℤ) :=
  ∀ i j, i < n → j < n → (∀ b, b < m → R i b = R j b) → c i = c j

/-- An elementary integral dual to the column assignment.
The support inequality concerns every nonzero prefix competitor, encoded by its
indices and two integer valuations. No finite list of competitors is fixed in advance. -/
theorem simultaneous {R : MatrixCost} {n m : ℕ} (h : Ordered R n m) (hn : 0 < n) :
    ∃ c t : ℕ → ℤ, feasible R n m c t ∧ shared R n m c ∧
      (∀ j, j < n → c j + t j = R j j) ∧
      (∑ j : Fin n, (c j + t j - R j j)) = 0 ∧
      (∑ j : Fin n, c j) + (∑ b : Fin n, t b) = (∑ j : Fin n, R j j) ∧
      (∀ σ : Equiv.Perm (Fin n), (∑ j : Fin n, R j (σ j)) ≤ ∑ j : Fin n, R j j) ∧
      (∀ c' t', feasible R n m c' t' →
        (∑ j : Fin n, c j) + (∑ b : Fin n, t b) ≤
        (∑ j : Fin n, c' j) + ∑ b : Fin n, t' b) ∧
      (∀ (σ : Fin n → ℕ), (∀ j, j.val ≤ σ j) → (∀ j, σ j < m) →
        ∀ u v : ℤ, value (R (n-1)) (initial n) u ≤ value (R (n-1)) σ v →
          value t (initial n) u ≤ value t σ v) := by
  exact ⟨cost R n, price R n, h.fit, fun _ _ hi hj e => h.same hi hj e,
    fun j _ => exactDiagonal R n j, h.unitCoefficient.1, priced R n,
    h.maximal, fun _ _ he => minimal h.short he, h.leading hn⟩

end KSMixed