import OpenMatchWord

namespace OpenMatch

open Finset

variable {ι : Type*} [DecidableEq ι]
variable {s : Finset ι} {p q : ι → ι} {x y : ι}

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

structure System (ι M : Type*) [DecidableEq ι] [AddCommGroup M] [Module ℚ M] where
  value : Finset ι → (ι → ι) → M
  pair : M
  cap : ι → ι → M →ₗ[ℚ] M
  tiny : ∀ {s p}, Pairs s p → s.card = 2 → value s p = pair
  loop : ∀ {s p x y}, Pairs s p → 2 < s.card → x ∈ s → y ∈ s →
    x ≠ y → p x = y → cap x y (value s p) = 0
  join : ∀ {s p x y}, Pairs s p → 2 < s.card → x ∈ s → y ∈ s →
    x ≠ y → p x ≠ y → cap x y (value s p) = value (dropPair s x y) (splice p x y)

def Tests (D : System ι M) (s : Finset ι) (q : ι → ι) (L : M →ₗ[ℚ] M) : Prop :=
  ∀ p, Pairs s p → L (D.value s p) = bit s p q • D.pair

theorem test_pair (D : System ι M) (hq : Pairs s q) (hs : s.card = 2) :
    Tests D s q LinearMap.id := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
  intro p hp
  rw [hit (linked_two hq hi hs),one_smul,D.tiny hp hs]
  rfl

end OpenMatch
