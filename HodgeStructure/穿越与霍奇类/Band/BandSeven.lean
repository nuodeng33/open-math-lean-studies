import BandWords

namespace Band

variable {P : Type}

theorem seven [Fintype P] (ord : P → (Fin (6+1) ⊕ Fin 0) ≃ Fin 7)
    (word : P → Bool → Fin (6+1) → Fin 3 × Bool)
    (h : ∀ y : Fin 7 → Fin 3 × Bool, ∃ p b, ∀ i,
      y (ord p (.inl i)) = word p b i) : 139968 ≤ Fintype.card P := by
  have e := wordBound (by simp) ord word h
  rw [Fintype.card_fin] at e
  exact e

end Band
