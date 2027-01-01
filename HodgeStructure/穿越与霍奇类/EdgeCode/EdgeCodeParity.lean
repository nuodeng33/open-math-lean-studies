import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace EdgeCode

abbrev Bit := ZMod 2

variable {V : Type*}

def parity (c : V → ℕ) : V → Bit := fun i => (c i : Bit)
def lift (v : V → Bit) : V → ℕ := fun i => (v i).val

theorem two_cases (a : Bit) : a = 0 ∨ a = 1 := (by decide : ∀ b : Bit, b = 0 ∨ b = 1) a

theorem pair_cancel (v : V → Bit) : v + v = 0 := by
  funext i
  have h : ∀ a : Bit, a + a = 0 := by decide
  exact h (v i)

theorem parity_sum (c d : V → ℕ) : parity (c+d) = parity c + parity d := by
  ext i
  exact Nat.cast_add ..

theorem parity_lift (x : V → Bit) : parity (lift x) = x := by
  funext i; exact ZMod.natCast_zmod_val _

theorem half_counts {m n : V → ℕ} (h : parity m = parity n) :
    m + (fun i => n i / 2) + (fun i => n i / 2) =
      n + (fun i => m i / 2) + (fun i => m i / 2) := by
  funext i
  have hr : m i % 2 = n i % 2 :=
    (ZMod.natCast_eq_natCast_iff' _ _ 2).mp (congrFun h i)
  simp only [Pi.add_apply]
  omega

end EdgeCode
