import BandOverlap
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum

namespace Band

variable {J P L : Type} {k n : ℕ}

def transfer (ord : P → (Fin (k+1) ⊕ Fin n) ≃ J)
    (word : P → Bool → Fin (k+1) → L × Bool)
    (e : P × Bool × (Fin n → L × Bool)) (j : J) : L × Bool :=
  Sum.elim (word e.1 e.2.1) e.2.2 ((ord e.1).symm j)

theorem onto (ord : P → (Fin (k+1) ⊕ Fin n) ≃ J)
    (word : P → Bool → Fin (k+1) → L × Bool)
    (h : ∀ y : J → L × Bool, ∃ p b, ∀ i,
      y (ord p (.inl i)) = word p b i) : Function.Surjective (transfer ord word) := by
  intro y
  obtain ⟨p,b,hp⟩ := h y
  refine ⟨(p,b,fun i => y (ord p (.inr i))),?_⟩
  funext j
  obtain ⟨i,rfl⟩ := (ord p).surjective j
  cases i with
  | inl i => simpa [transfer] using (hp i).symm
  | inr i => simp [transfer]

theorem wordBound [Fintype P] [Fintype J] [Fintype L] [Nonempty L]
    (hj : Fintype.card J = k+1+n)
    (ord : P → (Fin (k+1) ⊕ Fin n) ≃ J)
    (word : P → Bool → Fin (k+1) → L × Bool)
    (h : ∀ y : J → L × Bool, ∃ p b, ∀ i,
      y (ord p (.inl i)) = word p b i) :
    2^k * (Fintype.card L)^(k+1) ≤ Fintype.card P := by
  classical
  have e := Fintype.card_le_of_surjective _ (onto ord word h)
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin, hj] at e
  rw [pow_add, mul_pow (Fintype.card L) 2 (k+1), pow_succ 2 k] at e
  apply le_of_mul_le_mul_right _ (show 0 < 2 * (Fintype.card L * 2)^n from
    Nat.mul_pos (by decide) (pow_pos (Nat.mul_pos Fintype.card_pos (by decide)) _))
  exact le_trans (le_of_eq (by ring)) e

end Band
