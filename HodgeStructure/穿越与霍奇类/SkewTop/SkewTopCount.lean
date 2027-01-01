import SkewTopDistinct

namespace SkewTop

open Equiv Equiv.Perm
variable {n : ℕ}
open Module
variable {V : Type*} [AddCommGroup V] [Module ℚ V] {B : Form V}

theorem signed_product (τ σ : Perm (Sites n)) :
    signed (τ * σ) = signed τ * signed σ := by
  unfold signed
  rw [map_mul, Units.val_mul, Int.cast_mul]

theorem redirect (B : Form V) (z : Sites n → V) (τ σ : Perm (Sites n)) :
    value B (z ∘ τ) σ = signed τ * value B z (τ * σ) := by
  unfold value
  rw [signed_product, ← mul_assoc, ← mul_assoc, signed_square, one_mul]
  rfl

theorem permuted (B : Form V) (z : Sites n → V) (τ : Perm (Sites n)) :
    total B (z ∘ τ) = signed τ * total B z := by
  unfold total
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft τ)
  exact fun σ => redirect B z τ σ

theorem vanishes {z : Sites n → V} {u v : Sites n} (hu : u ≠ v) (hz : z u = z v) :
    total B z = 0 := by
  have he : z ∘ swap u v = z := by
    funext x
    by_cases h : x = u
    · subst x; simp [hz]
    by_cases h' : x = v
    · subst x; simp [hz]
    simp [swap_apply_of_ne_of_ne h h']
  have hs := permuted B z (swap u v)
  rw [he,signed,sign_swap hu] at hs
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul,one_mul] at hs
  linarith

end SkewTop
