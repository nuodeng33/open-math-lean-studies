import HodgeWindowFrame

namespace HodgeWindow

variable {A : Type*} [AddCommGroup A] {B : Type*} [AddCommGroup B]

theorem iter_zero (P : Frame A) (m : ℕ) : P.L^[m] 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]

theorem detect_early (P : Frame A) (m n : ℕ) (h : m ≤ n)
    {x : A} (hx : x ∈ P.wt (-(n : ℤ))) (hz : P.L^[m] x = 0) : x = 0 := by
  apply P.detect n hx
  have e : P.L^[n-m+m] x = 0 := by
    rw [Function.iterate_add_apply, hz, iter_zero]
  rwa [Nat.sub_add_cancel h] at e

theorem rise_two (P : Frame A) (n : ℕ) {x : A} (hx : x ∈ P.wt (-(n : ℤ))) :
    ∃ y ∈ P.wt (-((n+2 : ℕ) : ℤ)), P.L^[n+2] y = P.L^[n+1] x := by
  apply P.cover (n+2)
  have u := step P hx (n+1)
  rwa [show -(n : ℤ) + 2 * ↑(n+1) = ((n+2 : ℕ) : ℤ) by omega] at u

structure Lower (P : Frame A) (Q : Frame B) where
  f : A →+ B
  delta : ℕ
  pos : 0 < delta
  link : ∀ x, f (P.L x) = Q.L (f x)
  grade : ∀ {i : ℤ} {x : A}, x ∈ P.wt i → f x ∈ Q.wt (i - delta)

end HodgeWindow
