import SkewTopBlock

namespace SkewTop

open Equiv Equiv.Perm
variable {n : ℕ}

def signed (σ : Perm (Sites n)) : ℚ := (↑(sign σ) : ℤ)

theorem sign_wire (r : Recipe n) :
    sign (wire r) = ∏ i, sign (switch (r.2 i)) := by
  unfold wire
  rw [map_mul, even_base, one_mul, sign_prodCongrRight]

theorem word_weight (r : Recipe n) :
    signed (wire r) = ∏ i, entry (switch (r.2 i) false) (switch (r.2 i) true) := by
  rw [signed, sign_wire, Units.coe_prod, Int.cast_prod]
  exact Finset.prod_congr rfl fun i _ => sign_single (r.2 i)

theorem signed_square (σ : Perm (Sites n)) : signed σ * signed σ = 1 := by
  rw [← sq, signed, ← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq]
  simp

end SkewTop
