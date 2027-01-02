import SegHom

namespace KSSegre
variable {R : Type} [CommRing R]

theorem addStep {r x y x' y' : R} (h : r ∣ x-y) (k : r ∣ x'-y') :
    r ∣ (x+x')-(y+y') := by
  rw [show (x+x')-(y+y')=(x-y)+(x'-y') by ring]
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := k
  exact ⟨s+t, by rw [hs,ht,mul_add]⟩

theorem prodStep {r x y x' y' : R} (h : r ∣ x-y) (k : r ∣ x'-y') :
    r ∣ x*x'-y*y' := by
  rw [show x*x'-y*y'=(x-y)*x'+y*(x'-y') by ring]
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := k
  exact ⟨s*x'+y*t, by rw [hs,ht]; ring⟩

theorem sameStep (r x : R) : r ∣ x-x := by simp

theorem powerStep {r x y : R} (h : r ∣ x-y) (m : ℕ) :
    r ∣ x^m - y^m := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact prodStep ih h

theorem minusStep {r x y x' y' : R} (h : r ∣ x-y) (k : r ∣ x'-y') :
    r ∣ (x-x')-(y-y') := by
  rw [show (x-x')-(y-y')=(x-y)-(x'-y') by ring]
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := k
  exact ⟨s-t, by rw [hs,ht,mul_sub]⟩

theorem coeffStep {r N N' j j' : R} (h : r ∣ N-N') (k : r ∣ j-j') (m : ℕ) :
    r ∣ (mulPow N j m).1 - (mulPow N' j' m).1 ∧
    r ∣ (mulPow N j m).2 - (mulPow N' j' m).2 := by
  induction m with
  | zero => simp [mulPow]
  | succ n ih =>
    simp only [mulPow]
    exact ⟨addStep (prodStep h ih.1) (prodStep k ih.2),
      addStep ih.1 (prodStep h ih.2)⟩

theorem clears (X Y D k l c a b : R) (m : ℕ) :
    a-b ∣ base X Y D k l c a m - base X Y D k l c b m := by
  have key := dvd_refl (a-b)
  have y := prodStep (addStep (sameStep (a-b) Y) key)
    (minusStep (sameStep (a-b) X) key)
  have w := (coeffStep (addStep (sameStep (a-b) (X*Y))
      (prodStep (sameStep (a-b) k) key))
    (prodStep (sameStep (a-b) (X*Y)) y) m).2
  exact prodStep (sameStep _ _) (minusStep
    (minusStep (sameStep _ _) (prodStep
      (prodStep (prodStep (sameStep _ _) y) (sameStep _ _)) w))
    (prodStep (prodStep y (sameStep _ _)) (powerStep (powerStep key m) 2)))

end KSSegre
