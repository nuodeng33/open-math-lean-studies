import DiskCore
import Mathlib.Tactic.Ring

namespace ColumnDisk
variable {A M : Type*} [Ring A] [AddCommGroup M]

/-- One-letter boundary after applying the zero-chain and one-chain traces. -/
theorem one_bar (t : A →+ M) (cyc : ∀ a b, t (a*b) = t (b*a)) (J a b : A) :
    -t (a*(J*b-b*J)) + t (J*(-a*b+b*a)) = 0 := by
  rw [mul_sub, map_sub, mul_add, neg_mul, mul_neg, map_add, map_neg]
  rw [cyc a (J*b),mul_assoc J b a,←mul_assoc a b J,cyc (a*b) J]
  abel

theorem two_mid (t : A →+ M) (cyc : ∀ a b, t (a*b) = t (b*a)) (a b c : A) :
    -t (a*(b*c)) + t ((c*a)*b) = 0 := by
  rw [mul_assoc c a b,cyc c (a*b),mul_assoc a b c,neg_add_cancel]

theorem two_last (t : A →+ M) (a b c : A) :
    -t ((a*b)*c) + t (a*(b*c)) = 0 := by
  rw [mul_assoc a b c,neg_add_cancel]

end ColumnDisk
