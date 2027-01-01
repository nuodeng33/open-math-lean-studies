import ConeActionBounds

namespace ConeAction

variable {V : Type*}

noncomputable def weight (a : V × V → ℝ) (s : List (V × V)) := (s.map a).sum

theorem split_inputs (H : V → ℝ) {P N Z : List (V × V)}
    (hz : ∀ x ∈ Z, charge H x = 0) :
    current H (P ++ N ++ Z) = current H P - current H (N.map turn) := by
  rw [join, join, silent_inputs hz, reversal]
  ring

theorem weight_add (a : V × V → ℝ) (s t : List (V × V)) :
    weight a (s ++ t) = weight a s + weight a t := by
  simp [weight]

theorem word_nn {a : V × V → ℝ} {s : List (V × V)} (ha : ∀ x ∈ s, 0 ≤ a x) :
    0 ≤ weight a s := by
  induction s with
  | nil => simp [weight]
  | cons x s ih =>
    exact add_nonneg (ha x List.mem_cons_self) (ih fun y hy => ha y (List.mem_cons_of_mem x hy))

theorem word_lower {b : V × V → ℝ} {s : List (V × V)} {H : V → ℝ} {t : ℝ}
    (ha : ∀ x ∈ s, (1 - t) * charge H x ≤ b x) :
    (1 - t) * current H s ≤ weight b s := by
  induction s with
  | nil => simp [weight, current]
  | cons x s ih =>
    have hw : weight b (x :: s) = b x + weight b s := by simp [weight]
    rw [hw, cons_charge, mul_add]
    exact add_le_add (ha x List.mem_cons_self) (ih fun y hy => ha y (List.mem_cons_of_mem x hy))

theorem budget {b : V × V → ℝ} {P N Z : List (V × V)} {H : V → ℝ} {t : ℝ}
    (ha : ∀ x ∈ P, (1 - t) * charge H x ≤ b x) :
    (1 - t) * current H P + weight b (N ++ Z) ≤ weight b (P ++ N ++ Z) := by
  rw [List.append_assoc, weight_add b P]
  exact add_le_add_left (word_lower ha) _

end ConeAction
