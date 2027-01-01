import TenSign

namespace FermatSigns

theorem sum_span (f : Nat → Bool) (n : Nat) :
    mass (spanTwo f) n + change f 0 ≤
      2 * mass (change f) n + change f n := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    have a := one_span f n
    rw [mass,mass]
    omega

theorem circle (f : Nat → Bool) (n : Nat) (anti : ∀ i, f (i+n) = !(f i))
    (t : 3 ≤ mass (spanTwo f) n) : 3 ≤ mass (change f) n := by
  have p := parity f n
  have a := anti 0
  have b := anti 1
  rw [Nat.zero_add] at a
  rw [Nat.add_comm] at b
  have d : change f 0 = change f n := by
    simp [change,a,b]
  have e : f n ≠ f 0 := by simp [a]
  have h := sum_span f n
  rw [ite_eq_right e] at p
  omega

theorem no_short_circle (f : Nat → Bool) (anti : ∀ i, f (i+8) = !(f i))
    (t : 4 ≤ mass (spanTwo f) 8) (h : mass (change f) 8 ≤ 2) : False := by
  have := circle f 8 anti (by omega)
  omega

end FermatSigns
