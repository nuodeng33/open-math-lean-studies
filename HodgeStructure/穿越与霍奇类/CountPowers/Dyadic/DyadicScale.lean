import DyadicEdges
import DyadicInteger

namespace DyadicBit

variable {w : ℕ → ℕ → ℤ}

def active (w : ℕ → ℕ → ℤ) (r i j : ℕ) (c : F) (n : ℕ) : F :=
  edge (modTwo (w r)) i j c n

theorem activeBelow (hw : ∀ k, Opposite (2^(k+1)) (w k)) (r l i j : ℕ)
    (c : F) (h : r < l) (n : ℕ) :
    active w r i j c (n+2^l) = active w r i j c n := by
  induction l generalizing n with
  | zero => omega
  | succ l ih =>
    by_cases hr : r=l
    · subst r
      exact period (reduce (hw l)) i j c n
    · rw [pow_succ,Nat.mul_two,← add_assoc,ih (by omega),ih (by omega)]

theorem atMost (hw : ∀ k, Opposite (2^(k+1)) (w k)) {r l i j a b : ℕ}
    {c e : F} (hij : i < j) (hj : j < 2^(r+1))
    (same : ∀ n, active w r i j c n = active w l a b e n) : r ≤ l := by
  by_contra! h
  apply nonperiod (reduce (hw r)) hij hj c
  intro n
  exact (same _).trans ((activeBelow hw l r a b e h n).trans (same n).symm)

theorem unique (hw : ∀ k, Opposite (2^(k+1)) (w k)) {r l i j a b : ℕ}
    {c e : F} (hij : i < j) (hj : j < 2^(r+1)) (hab : a < b) (hb : b < 2^(l+1))
    (same : ∀ n, active w r i j c n = active w l a b e n) :
    r = l ∧ i = a ∧ j = b ∧ c = e := by
  have h : r = l := le_antisymm (atMost hw hij hj same)
    (atMost hw hab hb (fun n => (same n).symm))
  subst l
  exact ⟨rfl, edgeUnique (reduce (hw r)) hij hj hab hb same⟩

theorem varying (hw : ∀ k, Opposite (2^(k+1)) (w k)) {r i j : ℕ}
    (c : F) (hij : i < j) (hj : j < 2^(r+1)) :
    ¬ ∃ z : F, ∀ n, active w r i j c n = z := by
  rintro ⟨z,hz⟩
  exact nonperiod (reduce (hw r)) hij hj c (fun n => (hz _).trans (hz n).symm)

end DyadicBit
