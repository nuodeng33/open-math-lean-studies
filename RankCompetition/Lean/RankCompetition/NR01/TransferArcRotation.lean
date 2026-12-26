module

public import RankCompetition.NR01.TransferDiagonalBound

/-! Cutting the circle of integer sites at an arbitrary position
preserves noncrossing and replaces some directed separations by
their complements. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace RankCompetition.NR01.Transfer.Arc

def shift (n t x : ℕ) := if t ≤ x then x-t else 2*n+x-t

def low (n t x y : ℕ) := min (shift n t x) (shift n t y)
def high (n t x y : ℕ) := max (shift n t x) (shift n t y)

variable {n t x y a b : ℕ}

lemma shift_eq (ht : t < 2*n) (hx : x < 2*n) (hy : y < 2*n)
    (h : shift n t x = shift n t y) : x = y := by
  unfold shift at h
  split at h <;> split at h <;> omega

lemma shift_cases (ht : t < 2*n) (hy : y < 2*n) (hxy : x < y) :
    (low n t x y = x-t ∧ high n t x y = y-t ∧ t ≤ x) ∨
    (low n t x y = y-t ∧ high n t x y = 2*n+x-t ∧ x < t ∧ t ≤ y) ∨
    (low n t x y = 2*n+x-t ∧ high n t x y = 2*n+y-t ∧ y < t) := by
  unfold low high shift
  by_cases h : t ≤ x
  · left
    simp only [ite_eq_left h,ite_eq_left (h.trans hxy.le)]
    omega
  by_cases h' : t ≤ y
  · right;left
    simp only [ite_eq_right h,ite_eq_left h']
    omega
  right;right
  simp only [ite_eq_right h,ite_eq_right h']
  omega

lemma shift_gap (ht : t < 2*n) (hy : y < 2*n) (hxy : x < y) :
    high n t x y - low n t x y = y-x ∨
    high n t x y - low n t x y = 2*n-(y-x) := by
  rcases shift_cases ht hy hxy with h|h|h <;> omega

lemma shift_nest (ht : t < 2*n) (hy : y < 2*n) (hxy : x < y)
    (hb : b < 2*n) (hab : a < b)
    (h₁ : x < a → a < y → b ≤ y) (h₂ : a < x → x < b → y ≤ b)
    (ha : low n t x y < low n t a b) (hc : low n t a b < high n t x y) :
    high n t a b ≤ high n t x y := by
  rcases shift_cases ht hy hxy with h|h|h <;>
    rcases shift_cases ht hb hab with g|g|g <;> omega

def start (n x y : ℕ) := if y-x ≤ n then x else y

lemma shift_from (hx : x < y) (hy : y < 2*n) :
    let a := start n x y
    a < 2*n ∧ low n a x y = 0 ∧ high n a x y ≤ n := by
  unfold start low high shift
  dsimp only
  split <;> split_ifs <;> omega

end RankCompetition.NR01.Transfer.Arc
