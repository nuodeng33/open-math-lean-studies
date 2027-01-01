import CFDual

namespace ChainFill

variable {X Y : Type} [AddCommGroup Y]

def fill (u : X → X) (j : Y → Y) (c : X → Y) (z : X × Y) : X × Y :=
  (u z.1, j z.2 + c z.1)

theorem iterate_one (u : X → X) (j : Y → Y) (c : X → Y)
    (hc : ∀ x, c (u x) = 0) (z : X × Y) (i : ℕ) :
    (fill u j c)^[i+1] z = (u^[i+1] z.1, j^[i] (j z.2 + c z.1)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    rw [Function.iterate_succ_apply' u (i+1), Function.iterate_succ_apply' u i,
      Function.iterate_succ_apply' j i]
    simp only [fill, hc, add_zero]

theorem iterate_two (u : X → X) (j : Y → Y) (c : X → Y)
    (hc : ∀ x, c (u (u x)) = 0) (z : X × Y) (i : ℕ) :
    (fill u j c)^[i+2] z =
      (u^[i+2] z.1, j^[i] (j (j z.2 + c z.1) + c (u z.1))) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply' u (i+2),
      Function.iterate_succ_apply' u (i+1), Function.iterate_succ_apply' u i,
      Function.iterate_succ_apply' j i]
    simp only [fill, hc, add_zero]

variable [AddCommGroup X]

theorem whole (r : ℕ) (u : X → X) (j : Y → Y) (c : X → Y)
    (hu : ∀ x, u^[r+2] x = 0) (hj : ∀ y, j^[r] y = 0)
    (hc : ∀ x, c (u (u x)) = 0) (z : X × Y) :
    (fill u j c)^[r+2] z = (0,0) := by
  rw [iterate_two _ _ _ hc, hu, hj]

theorem reduced (r : ℕ) (u : X → X) (j : Y → Y) (c : X → Y)
    (hu : ∀ x, u^[r+2] x = 0) (hj : ∀ y, j^[r+1] y = 0)
    (hc : ∀ x, c (u x) = 0) (jadd : ∀ x y, j (x+y) = j x + j y) (z : X × Y) :
    (fill u j c)^[r+2] z = (0,0) ∧
    (fill u j c)^[r+1] z = (u^[r+1] z.1, j^[r] (c z.1)) := by
  constructor
  · rw [iterate_one _ _ _ hc z (r+1), hu, hj]
  · rw [iterate_one _ _ _ hc]
    have : j^[r] (j z.2) = 0 := by
      simpa only [Function.iterate_succ_apply] using hj z.2
    have hsum (i : ℕ) (x y : Y) : j^[i] (x+y) = j^[i] x + j^[i] y := by
      induction i with
      | zero => rfl
      | succ i ih =>
        simp only [Function.iterate_succ_apply', ih, jadd]
    rw [hsum, this, zero_add]

end ChainFill
