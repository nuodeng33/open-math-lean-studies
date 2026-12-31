import PFBridge
import PFObstruction

namespace PFBridge

/-- Finite straightening can leave an error represented by an actual cycle.
A single upgrade suffices if the multiplier equals the upgrade factor. -/
theorem oneUpgrade {A B C : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [IsAddTorsionFree C] {m n : ℕ}
    (d : A →+ B) (δ : B →+ C) (sq : ∀ a, δ (d a) = 0)
    (hm : m ≠ 0) (hn : n ≠ 0)
    (x z y : B) (c t : C) (b : A) (f : B)
    (cx : δ x = n • c) (tz : δ z = n • t)
    (lift : y = (x-z) + d b + n • f)
    (u : A) (v : B) (bounded : m • y = d u + m • n • v) :
    c = t + δ (v - f) := by
  have diff : δ (x-z) = n • (c-t) := by
    rw [map_sub,cx,tz,nsmul_sub]
  have h := compatible d δ sq hm hn (x-z) y (c-t) b f diff lift u v bounded
  rw [← h, add_comm, sub_add_cancel]

theorem escape {C : Type} [AddCommGroup C]
    (p k q : ℕ) (z w : C) (compat : z = (p^k) • w)
    (hz : (p^q) • z ≠ 0) : (p^(q+k)) • w ≠ 0 := by
  rw [compat] at hz
  rwa [Nat.pow_add, Nat.mul_comm, mul_nsmul]

section
open Ext
variable {G : Type} [AddCommGroup G]

/-- An additive readout of the table, after the relations have been lifted. -/
theorem triangle_readout (read : Nat → G)
    (add : ∀ p q : Form, read (bits (p ++ q)) = read (bits p) + read (bits q))
    (land : read (bits (H false ⬝ C false)) = 0)
    (quadratic : read (bits (T false ⬝ sumV false)) = 0) :
    read (bits (F false)) = read (bits (Z false)) := by
  rw [triangle,add,add,land,quadratic,add_zero,add_zero]

theorem triangle_reduce {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (read : Nat → G)
    (add : ∀ p q : Form, read (bits (p ++ q)) = read (bits p) + read (bits q))
    (land : read (bits (H false ⬝ C false)) = 0)
    (b : A →+ B →+ G) (x : A) (y z : B)
    (quad : read (bits (T false ⬝ sumV false)) = b x y)
    (hx : 2 • x = 0) (hy : y = 2 • z) :
    read (bits (F false)) = read (bits (Z false)) := by
  exact triangle_readout read add land (quad.trans (divisibleAgainstTorsion b x y z hx hy))

end
end PFBridge
