import Mathlib.Data.Nat.Choose.Basic

/-! Exact rigidity of the geometric ranks used in the block partition test. -/

namespace KSTriad

theorem step {n i : ℕ} (h : i < n / 2) :
    n.choose i < n.choose (i + 1) := by
  have he := Nat.choose_succ_right_eq n i
  have hi : i + 1 < n - i := by omega
  have hp := Nat.mul_lt_mul_of_pos_left hi (Nat.choose_pos (n := n) (k := i) (by omega))
  rw [← he] at hp
  exact Nat.lt_of_mul_lt_mul_right hp

theorem rise {n i j : ℕ} (h : i < j) (hb : j ≤ n / 2) :
    n.choose i < n.choose j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hj := step (n := n) (i := j) (by omega)
    by_cases he : i = j
    · rwa [he]
    · exact (ih (by omega) (by omega)).trans hj

theorem fold_half {n i : ℕ} (hi : i ≤ n) :
    n.choose i = n.choose (min i (n-i)) := by
  rcases le_total i (n-i) with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h,Nat.choose_symm hi]

theorem choose_pair {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (he : n.choose i = n.choose j) :
    i = j ∨ i + j = n := by
  rw [fold_half hi,fold_half hj] at he
  rcases lt_trichotomy (min i (n-i)) (min j (n-j)) with h|h|h
  · exact (ne_of_lt (rise (n := n) h (by omega)) he).elim
  · omega
  · exact (ne_of_lt (rise (n := n) h (by omega)) he.symm).elim

def rankAt (n i : ℕ) := 4 * (n-2).choose (i-1)

theorem equal_length {n i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (hs : i + j < n) (he : rankAt n i = rankAt n j) : i = j := by
  have h : (n-2).choose (i-1) = (n-2).choose (j-1) := by
    unfold rankAt at he
    omega
  have hc := choose_pair (n := n-2) (i := i-1) (j := j-1)
    (by omega) (by omega) h
  omega

end KSTriad