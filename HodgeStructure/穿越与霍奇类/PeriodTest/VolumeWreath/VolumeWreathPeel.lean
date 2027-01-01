import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Select a prescribed multidegree with pure cup pairings without using
Künneth projectors. The source and desired tables have the same histogram.
Only the second moment of that condition is needed. -/
namespace VolumeWreath
variable {I : Type*} [Fintype I]

theorem variance_term (u v a : ℤ) (h : u + v = 2*a) :
    2 * (u^2 + v^2) = 4*a^2 + (u-v)^2 := by
  have hh := congrArg (fun t : ℤ => t^2) h
  calc
    _ = (u+v)^2 + (u-v)^2 := by ring
    _ = _ := by rw [hh]; ring

theorem peel_moment (s t : I → ℤ) (e : I ≃ I)
    (h : ∀ i, s i + s (e i) = 2 * t i)
    (hm : ∑ i, (s i)^2 = ∑ i, (t i)^2) : s = t := by
  have hev := Equiv.sum_comp e (fun i => (s i)^2)
  have hz : (∑ i, (s i - s (e i))^2) = 0 := by
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl
      (fun i _ => variance_term _ _ _ (h i))
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hev, Finset.sum_add_distrib,
      ← Finset.mul_sum, hm] at hsum
    omega
  funext i
  have hle : (s i - s (e i))^2 ≤ ∑ j, (s j - s (e j))^2 :=
    Finset.single_le_sum (f := fun j => (s j - s (e j))^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [hz] at hle
  have heq := (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
  have := h i
  omega

theorem peel {s t : I → ℤ} (e σ : I ≃ I)
    (ht : ∀ i, s i = t (σ i)) (h : ∀ i, s i + s (e i) = 2 * t i) :
    s = t := by
  apply peel_moment s t e h
  simp only [ht]
  exact Equiv.sum_comp σ (fun i => (t i)^2)

end VolumeWreath
