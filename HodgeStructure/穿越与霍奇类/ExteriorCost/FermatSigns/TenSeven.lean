import TenCircle

namespace FermatSigns

def ones (f : Nat → Bool) (i : Nat) : Nat := if f i then 1 else 0

def swap (f u : Nat → Bool) (i : Nat) : Bool := f i ^^ u i

theorem xor_parity (f u : Nat → Bool) (n : Nat) :
    mass (ones (swap f u)) n % 2 =
      (mass (ones f) n + mass (ones u) n) % 2 := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [mass, mass, mass]
    have foo : ones (swap f u) n % 2 = (ones f n + ones u n) % 2 := by
      unfold ones swap
      cases f n <;> cases u n <;> decide
    omega

theorem odd_column (f u : Nat → Bool) (n : Nat)
    (t : mass (ones u) n % 2 = 1) :
    mass (ones (swap f u)) n ≠ mass (ones f) n := by
  have h := xor_parity f u n
  omega

theorem eliminate_seven (f u : Nat → Bool)
    (t : mass (ones u) 6 = 3) (h : mass (ones f) 6 = 3)
    (k : mass (ones (swap f u)) 6 = 3) : False := by
  exact odd_column f u 6 (by omega) (by omega)

end FermatSigns
