/-! A small tame weight interval excludes every nontrivial block cycle. -/
namespace PrimeSweep

theorem cycle_gap (m n p : Nat) (h : n<p-1) (hm : 0<m) :
    n*m < (p-1)*m := Nat.mul_lt_mul_of_pos_right h hm

theorem small_gap (a b n p m : Nat) (h : n<p-1) (hm : 0<m)
    (ha : a≤m) : n*(a-b)<(p-1)*m := by
  have h0 := Nat.mul_le_mul_left n (show a-b ≤ m by omega)
  exact Nat.lt_of_le_of_lt h0 (cycle_gap m n p h hm)

theorem no_perm (a b n p m : Nat) (h : n<p-1) (hm : 0<m)
    (ha : a≤m) (hb : b≤m)
    (hc : (p-1)*m ≤ n*(a-b) ∨ (p-1)*m ≤ n*(b-a)) : False := by
  have h1 := small_gap a b n p m h hm ha
  have h2 := small_gap b a n p m h hm hb
  omega

def count {R : Type} [Lean.Grind.Ring R] : Nat → R
  | 0 => 0
  | n+1 => count n + 1

theorem repeated_shear {R : Type} [Lean.Grind.Ring R] (n : Nat)
    (a : R) (ha : a*a=0) :
    (1+a)^n=1+(count n:R)*a := by
  induction n with
  | zero => simp only [count];grind
  | succ n ih =>
    rw [Lean.Grind.Semiring.pow_succ,ih]
    calc
      (1+(count n:R)*a)*(1+a) = 1+(count n:R)*a+a+(count n:R)*(a*a) := by grind
      _ = 1+(count (n+1):R)*a := by rw [ha,count]; grind
end PrimeSweep
