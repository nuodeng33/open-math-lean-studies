import FiberTube

namespace FiberTransfer

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]
  (P : ℕ → W → Prop) (f : V →+ W)

theorem lift_from_grades (b : ℕ)
    (top : ∀ y, P b y → y = 0)
    (step : ∀ i, i < b → ∀ y, P i y → ∃ z, P (i+1) (y - f z))
    (i : ℕ) (h : i ≤ b) (y : W) (mem : P i y) :
    ∃ z, f z = y := by
  obtain ⟨k,hk⟩ : ∃ k, i+k=b := ⟨b-i,by omega⟩
  clear h
  induction k generalizing i y with
  | zero =>
    have hi : i=b := by omega
    subst i
    exact ⟨0, (map_zero f).trans (top y mem).symm⟩
  | succ k ih =>
    obtain ⟨z,hz⟩ := step i (by omega) y mem
    obtain ⟨v,hv⟩ := ih (i+1) (y-f z) hz (by omega)
    exact ⟨v+z,by rw [map_add,hv,sub_add_cancel]⟩

theorem leray (a n : ℕ) (ha : a ≤ n)
    (all : ∀ y, P 0 y) (top : ∀ y, P (a+1) y → y = 0)
    (edge : ∀ i q, i+q=n → n-a ≤ q → ∀ y, P i y → ∃ z, P (i+1) (y-f z)) :
    Function.Surjective f := by
  intro y
  apply lift_from_grades P f (a+1) top _ 0 (by omega) y (all y)
  intro i hi
  exact edge i (n-i) (by omega) (by omega)

end FiberTransfer
