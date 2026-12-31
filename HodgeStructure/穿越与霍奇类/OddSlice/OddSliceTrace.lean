import OddSliceNewton
import Mathlib.Data.Fintype.BigOperators

/-! Replacing one or two final variables in an odd Newton relation. -/
namespace OddSlice
open Finset
variable {R I : Type*} [CommRing R] [Fintype I]

def append (u : I → R) (x : R) : Option I → R
  | none => x
  | some i => u i

theorem one_block (p : ℕ) (hp : p % 2 = 1) (hi : Fintype.card I + 1 = p)
    (u : I → R) (x : R) (h : lowerOdd (append u x) p) :
    ∑ i, (u i)^p + x^p = (p:R)*x * ∏ i, u i := by
  have tag : Fintype.card (Option I) = p := by simp [hi]
  have e := sum_identity _ p hp tag h
  rw [Fintype.sum_option, Fintype.prod_option] at e
  simp only [append] at e
  rw [add_comm, e, mul_assoc]

def dickson (u v : R) : ℕ → R
  | 0 => 2
  | 1 => u
  | k+2 => u * dickson u v (k+1) - v * dickson u v k

theorem root_formula (x y : R) (n : ℕ) :
    dickson (x+y) (x*y) n = x^n + y^n := by
  match n with
  | 0 => simp [dickson, one_add_one_eq_two]
  | 1 => simp [dickson]
  | k+2 =>
    rw [dickson, root_formula x y (k+1), root_formula x y k]
    ring
termination_by n

theorem scale_dickson (u v a : R) (n : ℕ) :
    dickson (a*u) (a^2*v) n = a^n * dickson u v n := by
  match n with
  | 0 => simp [dickson]
  | 1 => simp [dickson]
  | k+2 =>
    rw [dickson, show dickson u v (k+2) = u*dickson u v (k+1)-v*dickson u v k from rfl, scale_dickson u v a (k+1), scale_dickson u v a k]
    ring
termination_by n

theorem eliminate (p : ℕ) (hp : p % 2 = 1) (hi : Fintype.card I + 2 = p)
    (u : I → R) (x y L T : R) (hs : x+y = L) (ht : x*y = T)
    (h : lowerOdd (append (append u x) y) p) :
    ∑ i, (u i)^p - (p:R)*T * ∏ i, u i = -dickson L T p := by
  have tag : Fintype.card (Option I) + 1 = p := by rw [Fintype.card_option, ← hi]
  have e := one_block p hp tag (append u x) y h
  rw [Fintype.sum_option, Fintype.prod_option] at e
  simp only [append] at e
  rw [← hs, ← ht, root_formula]
  calc
    _ = (x^p + ∑ i, (u i)^p + y^p) - (p:R)*y*(x*∏ i, u i) - (x^p+y^p) := by ring
    _ = _ := by rw [e, sub_self, zero_sub]

theorem two_edges (p : ℕ) (hp : p % 2 = 1) (hi : Fintype.card I + 2 = p)
    (u v : I → R) (x y z w a b L M P Q : R)
    (hx : x+y = L) (hy : x*y = a*P*Q)
    (hz : z+w = M) (hw : z*w = b*P*Q)
    (hj : lowerOdd (append (append u x) y) p)
    (hk : lowerOdd (append (append v z) w) p) :
    (∑ i, (u i)^p - (p:R)*(a*P*Q) * ∏ i, u i) +
    (∑ i, (v i)^p - (p:R)*(b*P*Q) * ∏ i, v i) =
    -(dickson L (a*P*Q) p + dickson M (b*P*Q) p) := by
  rw [eliminate p hp hi u x y L (a*P*Q) hx hy hj,
      eliminate p hp hi v z w M (b*P*Q) hz hw hk, neg_add]

theorem conic_equation (p : ℕ) (a b l m t s w : R) :
    1 + (t^2)^p + (s^2)^p + (s*w)^p -
    (dickson (t*l) (a*t^2) p + dickson (t*m) (b*t^2) p) =
    1 + (t^p)^2 + (s^p)^2 + s^p*w^p - t^p*(dickson l a p + dickson m b p) := by
  rw [mul_comm a, mul_comm b, scale_dickson, scale_dickson, mul_pow, mul_add]
  simp only [← pow_mul, Nat.mul_comm]

end OddSlice
