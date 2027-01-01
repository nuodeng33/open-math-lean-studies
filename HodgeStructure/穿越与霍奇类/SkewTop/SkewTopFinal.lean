import SkewTopTop

namespace SkewTop

open Equiv Equiv.Perm
variable {n : ℕ}
open Module
variable {V : Type*} [AddCommGroup V] [Module ℚ V] {B : Form V}
variable [FiniteDimensional ℚ V]

theorem graph (Q : Form V) (J : End ℚ V)
    (hb : separates Q) (hs : ∀ x y, Q x y = Q y x)
    (hi : ∀ x y, Q (J x) (J y) = Q x y)
    (hj : ∀ x, J (J x) = -x) (hd : finrank ℚ V = 2*n) :
    volume (turn Q J) n ≠ 0 ∧
    (∃ z : Sites n → V, volume (turn Q J) n z = (n.factorial:ℚ)*2^n) ∧
    (∀ (z : Sites n → V) (τ : Perm (Sites n)),
      total (turn Q J) (z ∘ τ) = signed τ * total (turn Q J) z) ∧
    (∀ (z : Sites n → V) (u v : Sites n), u ≠ v → z u = z v → total (turn Q J) z = 0) := by
  have h := quarter Q J hb hs hi hj
  obtain ⟨z,hz,_⟩ := term_exists h hd.ge
  exact ⟨nonzero h hd.ge, ⟨z,(evaluated _ _).trans hz⟩, permuted _, fun _ _ _ => vanishes⟩

theorem reflection (Q : Form V) (J : End ℚ V)
    (hb : separates Q) (hs : ∀ x y, Q x y = Q y x)
    (hi : ∀ x y, Q (J x) (J y) = Q x y)
    (hj : ∀ x, J (J x) = -x) (hd : finrank ℚ V = 124) :
    volume (turn Q J) 62 ≠ 0 ∧
    (∃ z : Sites 62 → V, volume (turn Q J) 62 z = (Nat.factorial 62:ℚ)*2^62) := by
  have h := graph (n := 62) Q J hb hs hi hj hd
  exact ⟨h.1,h.2.1⟩

end SkewTop
