import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace KSSegre

variable {R : Type} [CommRing R]

def mulPow (N j : R) : ℕ → R × R
  | 0 => (1,0)
  | k+1 =>
    let p := mulPow N j k
    (N*p.1 + j*p.2, p.1 + N*p.2)

theorem rawNorm (N j : R) (m : ℕ) :
    (mulPow N j m).1 ^ 2 - j * (mulPow N j m).2 ^ 2 = (N^2-j)^m := by
  induction m with
  | zero => simp [mulPow]
  | succ k ih =>
    rw [mulPow, pow_succ (N^2-j), ← ih]
    dsimp only
    ring

theorem evaluate (N j v : R) (hv : v^2=j) (m : ℕ) :
    (mulPow N j m).1 + v * (mulPow N j m).2 = (N+v)^m := by
  induction m with
  | zero => simp [mulPow]
  | succ k ih =>
    rw [mulPow, pow_succ, ← ih, ← hv]
    dsimp only
    ring


def bracket (X Y u : R) := (1+X*u)*(1-Y*u)

theorem powers (X Y D k u : R) (hX : X=D+k) (hY : Y=D-k) (m : ℕ) :
    (mulPow (1+k*u) (bracket X Y u) m).1 ^ 2 -
       bracket X Y u * (mulPow (1+k*u) (bracket X Y u) m).2 ^ 2 =
    (D^m)^2 * (u^m)^2 := by
  rw [rawNorm, show (1+k*u)^2 - bracket X Y u = D^2*u^2 by
      rw [hX, hY]; unfold bracket; ring, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
  simp only [Nat.mul_comm]

end KSSegre
