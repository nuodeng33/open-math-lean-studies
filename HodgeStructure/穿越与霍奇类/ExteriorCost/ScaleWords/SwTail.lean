import SwExtract

namespace ScaleWords

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable {a x y z : Module.End K V} {i j m n : ℕ}

inductive Tail (x : Module.End K V) : Module.End K V → Prop
  | zero : Tail x 0
  | sq : Tail x (x*x)
  | mul {z : Module.End K V} (h : Tail x z) : Tail x (z*x)
  | add {y z : Module.End K V} (a : Tail x y) (b : Tail x z) : Tail x (y+z)
  | scale {z : Module.End K V} (c : K) (a : Tail x z) : Tail x (c • z)

theorem tail_power (x : Module.End K V) (n : ℕ) : Tail x (x^(n+2)) := by
  induction n with
  | zero => rw [pow_two]; exact Tail.sq
  | succ n ih =>
    rw [show n+1+2 = n+2+1 by omega,pow_succ]
    exact ih.mul

theorem tail_high (u : Pure a 1 x) (v : Tail x y) : High a 2 y := by
  have p := High.term (le_refl 1) u
  induction v with
  | zero => exact High.zero
  | sq => exact high_mul p p
  | mul _ ih => exact lower (high_mul ih p) (by omega)
  | add _ _ hl hr => exact hl.add hr
  | scale c _ h => exact h.scale c

theorem high_neg (v : High a n y) : High a n (-y) := by
  have z := v.scale (-1:K)
  rwa [neg_one_smul] at z

end ScaleWords
