import HodgeWindowLevel

namespace HodgeWindow

variable {I : Type*} {T : Motion I}

theorem prime_inj (h : third T) {p : ℕ} (hp : Nat.Prime p)
    {x : Grid I} (hz : tally T p x = 0) : x = 0 := by
  ext i
  change x i = 0
  induction hb : (x i).natAbs using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    obtain ⟨y,hy⟩ := total_step h hp hz
    have hi := congrFun hy i
    simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] at hi
    by_cases h0 : y i = 0
    · omega
    rw [hy] at hz
    have a := ih (y i).natAbs (by omega) (tally_mul hz) rfl
    exact (h0 a).elim

theorem telescope (T : Motion I) (n : ℕ) (x : Grid I) :
    tally T n (T x-x) = T^[n] x - x := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally, app_add, ih, map_sub, move, move, Function.iterate_succ_apply]
    exact sub_add_sub_cancel' _ _ _

theorem prime_fixed (h : third T) {p : ℕ} (hp : Nat.Prime p)
    {x : Grid I} (per : T^[p] x = x) : T x = x :=
  sub_eq_zero.mp (prime_inj h hp (x:=T x-x) (by rw [telescope, per, sub_self]))

end HodgeWindow
