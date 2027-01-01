import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Group.Int

/- Integer costs for the intermediate lattice of an ordered column. -/
namespace KSMixed

abbrev MatrixCost := ℕ → ℕ → ℤ

structure Ordered (R : MatrixCost) (n m : ℕ) : Prop where
  short : n ≤ m
  diff : ∀ i j b : ℕ, i ≤ j → j < n → b+1 < m →
    R j b - R j (b+1) ≤ R i b - R i (b+1)

def price (R : MatrixCost) (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | b+1 => price R n b + (R (min b (n-1)) (b+1) - R (min b (n-1)) b)

def cost (R : MatrixCost) (n j : ℕ) : ℤ := R j j - price R n j

def feasible (R : MatrixCost) (n m : ℕ) (c t : ℕ → ℤ) :=
  ∀ j b : ℕ, j < n → b < m → R j b ≤ c j + t b

variable {R : MatrixCost} {n m : ℕ}

namespace Ordered
variable (h : Ordered R n m)
include h

theorem rise {j : ℕ} (hj : j < n) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ j) :
    R j a - price R n a ≤ R j b - price R n b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    have hm := h.short
    have hh := h.diff (min b (n-1)) j b (by omega) hj (by omega)
    have he := ih (by omega)
    rw [price]
    omega

theorem fall {j : ℕ} (hj : j < n) {a b : ℕ} (ha : j ≤ a) (hab : a ≤ b)
    (hb : b < m) : R j b - price R n b ≤ R j a - price R n a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    have hh := h.diff j (min b (n-1)) b (by omega) (by omega) hb
    have he := ih (by omega)
    rw [price]
    omega

theorem fit : feasible R n m (cost R n) (price R n) := by
  intro j b hj hb
  unfold cost
  rcases le_total b j with he | he
  · have ht := h.rise hj he le_rfl
    omega
  · have ht := h.fall hj le_rfl he hb
    omega

theorem same {i j : ℕ} (hi : i < n) (hj : j < n)
    (hR : ∀ b : ℕ, b < m → R i b = R j b) :
    cost R n i = cost R n j := by
  have hm := h.short
  have ht := h.fit i j hi (by omega)
  have hu := h.fit j i hj (by omega)
  rw [hR j (by omega)] at ht
  rw [← hR i (by omega)] at hu
  unfold cost at *
  omega

end Ordered

theorem exactDiagonal (R : MatrixCost) (n j : ℕ) :
    cost R n j + price R n j = R j j := sub_add_cancel _ _

end KSMixed