module
public import BReflection.TransferWideNodeSoundness
public import Mathlib.Tactic.Ring

/-!
Exact linear combinations stored as base-2^64 coefficient vectors.
All arithmetic is checked by the kernel with inequalities preventing carry.
A zero vector in the original quotient means ideal membership.
-/
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxHeartbeats 1000000

abbrev B : ℕ := 18446744073709551616
abbrev U : ℕ := 65535
abbrev V : ℕ := 1099511627775

def digit (a i : ℕ) := a / (B ^ i) % B

def Bound (a k : ℕ) := ∀ i : ℕ, digit a i ≤ k

theorem digit_zero (a : ℕ) : digit a 0 = a % B := by
  simp [digit]

theorem digit_succ (a i : ℕ) : digit a (i+1) = digit (a / B) i := by
  simp only [digit, pow_succ', Nat.div_div_eq_div_mul]

theorem bound_zero (k : ℕ) : Bound 0 k := by
  intro i
  simp [digit]

theorem bound_head {a k : ℕ} (h : Bound a k) : a % B ≤ k := by
  simpa only [digit_zero] using h 0

theorem bound_tail {a k : ℕ} (h : Bound a k) : Bound (a / B) k := by
  intro i
  simpa only [digit_succ] using h (i+1)

theorem digit_and (a b i : ℕ) :
    digit (a &&& b) i = digit a i &&& digit b i := by
  have h : B = 2^64 := by decide
  simp only [digit, h, ← pow_mul, Nat.and_div_two_pow, Nat.and_mod_two_pow]

/-- The closed formula for a repeated mask only needs one integer comparison. -/
theorem bound_repeated (k : ℕ) (h : k < B) :
    ∀ (d m : ℕ), m + k * B^d = B*m+k → Bound m k := by
  intro d
  induction d with
  | zero =>
    intro m hm
    rw [pow_zero, mul_one] at hm
    have hm0 : m = 0 := by unfold B at *; omega
    subst m
    exact bound_zero k
  | succ d ih =>
    intro m hm
    rw [pow_succ, ← mul_assoc] at hm
    have mod : m%B = k := by
      unfold B at *
      omega
    have div : m/B + k*B^d = B*(m/B) + k := by
      unfold B at *
      omega
    intro i
    cases i with
    | zero => rw [digit_zero, mod]
    | succ i => rw [digit_succ]; exact ih _ div i

theorem bound_mask {k m a : ℕ} (hm : Bound m k) (ha : a &&& m = a) : Bound a k := by
  intro i
  rw [← ha, digit_and]
  exact Nat.le_trans Nat.and_le_right (hm i)

theorem muladd_split (a x y : ℕ) (h : a * (x % B) + y % B < B) :
    (a*x+y)%B = a*(x%B)+y%B ∧ (a*x+y)/B = a*(x/B)+y/B := by
  have eq : a*x+y = a*(x%B)+y%B + B*(a*(x/B)+y/B) := by
    calc
      a*x+y = a*(x%B + B*(x/B)) + (y%B + B*(y/B)) := by
        rw [Nat.mod_add_div, Nat.mod_add_div]
      _ = _ := by ring
  rw [eq]
  unfold B at *
  omega

theorem bound_muladd {u v x y : ℕ} (a : ℕ) (hx : Bound x u) (hy : Bound y v)
    (h : a*u + v < B) : Bound (a*x+y) (a*u + v) := by
  intro i
  induction i generalizing x y with
  | zero =>
    have le := Nat.add_le_add (Nat.mul_le_mul_left a (bound_head hx)) (bound_head hy)
    rw [digit_zero, (muladd_split _ _ _ (Nat.lt_of_le_of_lt le h)).1]
    exact le
  | succ i ih =>
    have le := Nat.add_le_add (Nat.mul_le_mul_left a (bound_head hx)) (bound_head hy)
    rw [digit_succ, (muladd_split _ _ _ (Nat.lt_of_le_of_lt le h)).2]
    exact ih (bound_tail hx) (bound_tail hy)

variable {A : Type*} [CommRing A]

def dot (f : ℕ → A) (x : ℕ) : ℕ → A
  | 0 => 0
  | d+1 => ((x % B : ℕ) : A) * f 0 + dot (fun i => f (i+1)) (x/B) d

theorem dot_zero (f : ℕ → A) (d : ℕ) : dot f 0 d = 0 := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih => simp only [dot, Nat.zero_mod, Nat.cast_zero, zero_mul, Nat.zero_div,
      zero_add, ih]

theorem dot_muladd (f : ℕ → A) (d : ℕ)
    {u v x y : ℕ} (a : ℕ) (hx : Bound x u) (hy : Bound y v)
    (h : a*u + v < B) :
    dot f (a*x+y) d = (a : A) * dot f x d + dot f y d := by
  induction d generalizing f x y with
  | zero => simp [dot]
  | succ d ih =>
    have le := Nat.add_le_add (Nat.mul_le_mul_left a (bound_head hx)) (bound_head hy)
    have hs := muladd_split _ _ _ (Nat.lt_of_le_of_lt le h)
    simp only [dot, hs.1, hs.2, ih _ (bound_tail hx) (bound_tail hy), Nat.cast_add,
      Nat.cast_mul]
    ring

theorem bound_term (i c : ℕ) (hc : c < B) : Bound (c * B^i) c := by
  induction i with
  | zero =>
    rw [pow_zero, mul_one]
    intro k
    cases k with
    | zero => rw [digit_zero, Nat.mod_eq_of_lt hc]
    | succ k =>
      rw [digit_succ, Nat.div_eq_of_lt hc]
      exact bound_zero _ _
  | succ i ih =>
    rw [pow_succ, ← mul_assoc]
    intro k
    cases k with
    | zero => simp [digit_zero]
    | succ k =>
      rw [digit_succ, Nat.mul_div_cancel _ (by decide : 0 < B)]
      exact ih k

theorem dot_term (f : ℕ → A) (d i c : ℕ) (hi : i < d) (hc : c < B) :
    dot f (c * B^i) d = (c : A) * f i := by
  induction d generalizing f i with
  | zero => omega
  | succ d ih =>
    cases i with
    | zero =>
      simp only [pow_zero, mul_one, dot, Nat.mod_eq_of_lt hc, Nat.div_eq_of_lt hc,
        dot_zero, add_zero]
    | succ i =>
      rw [pow_succ, ← mul_assoc, dot, Nat.mul_mod_left, Nat.mul_div_cancel _
        (by decide : 0 < B)]
      simp only [Nat.cast_zero, zero_mul, zero_add]
      exact ih _ i (by omega)

#print axioms bound_repeated
#print axioms bound_mask
#print axioms bound_muladd
#print axioms dot_muladd
#print axioms bound_term
#print axioms dot_term
end MultiplicationBudget.BReflection.TransferWide.Packet
