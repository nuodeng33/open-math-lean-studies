import ColumnsCompare

namespace Columns

variable {m q j i b : ℕ} {u : List ℕ}

variable {R : Type*}
open Finset

variable {s : Finset R} {Cs : List (Col R)}

theorem compare {As : List (Col R)}
    (g : valid s.card (Cs.map Col.n))
    (w : As.map Col.n = Cs.map Col.n)
    (h : ∀ c ∈ As, Function.Injective c.put) : count As s ≤ count Cs s := by
  rw [←ideal h,w]
  exact pessimistic g le_rfl

theorem recurrence (q j : ℕ) (u : List ℕ) :
    p (q::u) j = ((q:ℤ)-j)*p u j + j*p u (j-1) := by
  rw [p]; ring

theorem pos (g : valid m u) (s : j ≤ m) : 0 ≤ p u j := by
  induction u generalizing j with
  | nil => rw [p]; split <;> decide
  | cons q u ih =>
    obtain ⟨l,r⟩ := intro_head g
    rw [recurrence]
    exact add_nonneg (mul_nonneg (by omega) (ih r s)) (mul_nonneg (by omega) (ih r (by omega)))

def coeff (w : ℕ → ℤ) : List ℕ → ℕ → ℤ
  | [], n => if n = 0 then 1 else 0
  | q::u, 0 => w q * coeff w u 0
  | q::u, n+1 => w q * coeff w u (n+1) + coeff w u n

def paid (w : ℕ → ℤ) (u : List ℕ) (j : ℕ) : ℤ :=
  j.factorial * coeff w u j

end Columns
