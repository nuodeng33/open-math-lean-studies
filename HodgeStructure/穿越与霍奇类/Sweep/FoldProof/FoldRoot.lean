import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring

namespace FoldRoot
variable {R : Type*} [CommRing R]

/-- A scalar polynomial with a unit linear coefficient. -/
def root (a : R) (q : Polynomial R) (x : R) := a*x + x^2*q.eval x

/-- The steps are polynomial, so no division by a nilpotent is needed. -/
def inverseAt (b : R) (q : Polynomial R) (x : R) : ℕ → R
  | 0 => 0
  | n+1 => b * (x - (inverseAt b q x n)^2*q.eval (inverseAt b q x n))

theorem zeroOrder (a b : R) (q : Polynomial R) (x : R) (n : ℕ) :
    x ∣ inverseAt b q (root a q x) n := by
  induction n with
  | zero => exact dvd_zero _
  | succ n ih =>
    rw [inverseAt]
    apply dvd_mul_of_dvd_right
    apply dvd_sub
    · unfold root
      exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _)
    · exact dvd_mul_of_dvd_left (ih.trans (dvd_pow_self _ (by decide))) _

theorem step (a b : R) (ab : b*a=1) (q : Polynomial R)
    (x z : R) (n : ℕ) (hz : x ∣ z) (hn : x^n ∣ z-x) :
    x^(n+1) ∣ b*(root a q x - z^2*q.eval z)-x := by
  have eq : b*(root a q x - z^2*q.eval z)-x =
      -b*((z-x)*(z+x)*q.eval z + (q.eval z - q.eval x)*x^2) := by
    unfold root
    rw [mul_sub,mul_add,← mul_assoc,ab]
    ring
  rw [eq,pow_succ]
  apply dvd_mul_of_dvd_right
  apply dvd_add
  · exact dvd_mul_of_dvd_left (mul_dvd_mul hn (dvd_add hz (dvd_refl _))) _
  · exact mul_dvd_mul (hn.trans (Polynomial.sub_dvd_eval_sub z x q))
      (dvd_pow_self _ (by decide))

theorem improves (a b : R) (ab : b*a=1) (q : Polynomial R) (x : R) (n : ℕ) :
    x^(n+1) ∣ inverseAt b q (root a q x) n - x := by
  induction n with
  | zero => simp [inverseAt]
  | succ n ih =>
    rw [inverseAt]
    exact step a b ab q _ _ _ (zeroOrder a b q x n) ih

theorem restored (a b : R) (ab : b*a=1) (q : Polynomial R) (x : R) (n : ℕ)
    (hx : x^(n+1) = 0) : inverseAt b q (root a q x) n = x := by
  have h := improves a b ab q x n
  rw [hx, zero_dvd_iff, sub_eq_zero] at h
  exact h

theorem transport (S : R →+* R) (b : R) (hb : S b = b)
    (q : Polynomial R) (hq : ∀ z, S (q.eval z) = q.eval (S z)) (x : R) (n : ℕ) :
    S (inverseAt b q x n) = inverseAt b q (S x) n := by
  induction n with
  | zero => exact map_zero S
  | succ n ih =>
    simp only [inverseAt,map_mul,hb,map_sub,map_pow,hq,ih]

theorem preimage (a b : R) (ab : b*a=1) (q : Polynomial R)
    (S : R →+* R) (hb : S b = b) (hq : ∀ z, S (q.eval z) = q.eval (S z))
    (x : R) (n : ℕ) (hx : x^(n+1) = 0) (hS : S x = root a q x) :
    S (inverseAt b q x n) = x := by
  rw [transport S b hb q hq, hS, restored a b ab q x n hx]

end FoldRoot
