import Mathlib.Algebra.Ring.Basic

namespace ChainFill

variable {R : Type} [Ring R]

def ell (u t X d : R) (s : ℕ) : R :=
  u^(s+1)*X - t*(u^s*X*d)

def em (u t X Y b g : R) : R :=
  u*Y - t*(X*b) - t*(Y*g)

theorem through (t u : R) (hc : t*u = u*t) (i : ℕ) (x : R) :
    u^i * (t*x) = t*(u^i*x) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc u t, ← hc, mul_assoc, mul_assoc]

theorem ell_transfer (t u X d : R) (s : ℕ) (ht : t*t = 0) :
    t*ell u t X d s = t*(u^(s+1)*X) := by
  rw [ell, mul_sub, ← mul_assoc t t, ht, zero_mul, sub_zero]

theorem em_transfer (t u X Y b g : R) (s : ℕ)
    (ht : t*t = 0) (hc : t*u = u*t) :
    t*(u^s*em u t X Y b g) = t*(u^(s+1)*Y) := by
  rw [em, mul_sub (u ^ s), mul_sub (u ^ s), through t u hc, through t u hc,
    mul_sub t, mul_sub t,
    ← mul_assoc t t, ← mul_assoc t t, ht, zero_mul, zero_mul, sub_zero, sub_zero,
    ← mul_assoc (u ^ s) u, ← pow_succ]

theorem short (t u X d : R) (s : ℕ)
    (ht : t*t = 0) (hc : t*u = u*t) (hu : u^(s+2) = 0) :
    u*ell u t X d s = -(t*ell u t X d s)*d := by
  rw [ell_transfer t u X d s ht, ell, mul_sub, ← mul_assoc u (u^(s+1)),
    ← pow_succ', hu, zero_mul, zero_sub, ← mul_assoc u t, ← hc, mul_assoc,
    ← mul_assoc u (u^s*X), ← mul_assoc u (u^s), ← pow_succ', neg_mul,
    mul_assoc t]

theorem long (t u X Y b d g : R) (s : ℕ)
    (ht : t*t = 0) (hc : t*u = u*t) (hu : u^(s+2) = 0) :
    u^(s+1)*em u t X Y b g =
      -(t*ell u t X d s)*b - t*(u^s*em u t X Y b g)*g := by
  rw [ell_transfer t u X d s ht, em_transfer t u X Y b g s ht hc, em,
    mul_sub, mul_sub, through t u hc, through t u hc,
    ← mul_assoc (u^(s+1)) u, ← pow_succ, hu, zero_mul, zero_sub,
    ← mul_assoc (u^(s+1)) X, ← mul_assoc (u^(s+1)) Y, neg_mul,
    mul_assoc t, mul_assoc t (u^(s+1)*Y)]

theorem syzygy (t u X Y b d g : R) (s : ℕ)
    (ht : t*t = 0) (hc : t*u = u*t) (hu : u^(s+2) = 0) :
    u*ell u t X d s = -(t*ell u t X d s)*d ∧
    u^(s+1)*em u t X Y b g =
      -(t*ell u t X d s)*b - t*(u^s*em u t X Y b g)*g :=
  ⟨short t u X d s ht hc hu, long t u X Y b d g s ht hc hu⟩

end ChainFill
