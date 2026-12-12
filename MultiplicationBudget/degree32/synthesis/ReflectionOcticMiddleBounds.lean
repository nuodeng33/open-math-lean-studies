import Mathlib.Data.Int.Basic

namespace MF25.ReflectionOcticMiddleBounds

variable {r l m A B a b d k : ℤ}

def First (r l m a b : ℤ) : Prop :=
  0 < a ∧ 0 < b ∧ a ≤ 6*r + m ∧ b ≤ 7*r + l + m ∧
  b ≤ 3*r + l + m + 2*a ∧ a ≤ m + 2*b

def Second (r l m a b : ℤ) : Prop :=
  0 < a ∧ a ≤ 6*r + l + m ∧ b ≤ 7*r + m ∧ b ≤ 3*r + m + 2*a

theorem first_bounds (hr : 0 < r) (hl : 0 < l) (hm : 0 < m)
    (ha : 0 < A) (hb : 0 < B) (hA : A ≤ 6*r + m) (hB : B ≤ 7*r + l + m) :
    First r l m (min A (m + 2*B)) (min B (3*r + l + m + 2*A)) := by
  unfold First
  omega

theorem second_bounds (ha : 0 < A) (hA : A ≤ 6*r + l + m) (hB : B ≤ 7*r + m) :
    Second r l m A (min B (3*r + m + 2*A)) := by
  unfold Second
  omega

/-- Under the sum bound, an active a-bound excludes either active b-bound. -/
theorem first_exclusion (hl : 0 < l) (hm : 0 < m)
    (h : First r l m a b) (hs : a+b ≤ 5*r + l) :
    ¬ ((a = 6*r + m ∨ a = m + 2*b) ∧
       (b = 7*r + l + m ∨ b = 3*r + l + m + 2*a)) := by
  unfold First at h
  omega

theorem second_exclusion (hr : 0 < r) (hl : 0 < l) (hm : 0 < m)
    (h : Second r l m a b) (hs : a+b ≤ 5*r + l) :
    ¬ (a = 6*r + l + m ∧ (b = 7*r + m ∨ b = 3*r + m + 2*a)) := by
  unfold Second at h
  omega

/-- To honor the cap on b as well, the first allocation must be at least d-b. -/
theorem first_trim (hl : 0 < l) (hm : 0 < m)
    (h : First r l m a b) (hd : 0 < d) (hs : d < a+b) (hk : d = 2*k) :
    let aa := max (d-b) (min a (d/2))
    let bb := d-aa
    aa ≤ a ∧ bb ≤ b ∧ aa + bb = d ∧ First r l m aa bb := by
  dsimp
  unfold First at *
  omega

/-- No positivity or parity condition on the new total is needed here. -/
theorem second_trim (h : Second r l m a b) (hs : d < a+b) :
    let aa := a
    let bb := d-aa
    aa ≤ a ∧ bb ≤ b ∧ aa + bb = d ∧ Second r l m aa bb := by
  dsimp
  unfold Second at *
  omega

#print axioms first_bounds
#print axioms second_bounds
#print axioms first_exclusion
#print axioms second_exclusion
#print axioms first_trim
#print axioms second_trim

end MF25.ReflectionOcticMiddleBounds
