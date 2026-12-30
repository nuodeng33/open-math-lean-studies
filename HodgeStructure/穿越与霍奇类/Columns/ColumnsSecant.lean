import ColumnsConvex

namespace Columns

variable {m q j i b : ℕ} {u : List ℕ}

theorem decreasing (g : valid m u) (a : i ≤ j) (h : j+1 ≤ m) :
    gap u j ≤ gap u i := by
  induction j, a using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact le_trans (convex g j (by omega)) (ih (by omega))

theorem secant (g : valid m u) (h : j ≤ m) (v : b ≤ j) :
    p u j + (b:ℤ)*(p u (j-1)-p u j) ≤ p u (j-b) := by
  induction b with
  | zero => simp
  | succ i ih =>
    have k := decreasing g (i:=j-(i+1)) (j:=j-1) (by omega) (by omega)
    unfold gap at k
    rw [show j-1+1=j by omega,show j-(i+1)+1=j-i by omega] at k
    rw [Nat.cast_succ,add_mul,one_mul]
    have e := ih (by omega)
    omega

theorem tight (h : b ≤ 1) :
    p u j + (b:ℤ)*(p u (j-1)-p u j) = p u (j-b) := by
  rcases Nat.eq_zero_or_pos b with h0|h0
  · simp [h0]
  · simp [show b = 1 by omega]

end Columns
