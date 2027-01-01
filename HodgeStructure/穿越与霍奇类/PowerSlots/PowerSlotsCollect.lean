import PowerSlotsPowers

namespace PowerSlots

open Finset
variable {ι : Type} [Fintype ι] {p n : ℕ} {u a b : ι → ℚ}

theorem term_pair (h : Schedule p n u a b) (t : ℚ) (j : ℕ) (hj : j < p) :
    t * (coef p u a (j+1) * t^(p-(j+1))) +
      coef p u b (j+1) * t^(p-(j+1)) =
      coef p u a (j+1) * t^(p-j) - coef p u a (j+2) * t^(p-(j+1)) := by
  have hz := eq_neg_of_add_eq_zero_left (h.2.2.2 j hj)
  rw [hz, show p-j=p-(j+1)+1 from by omega, pow_succ]
  ring

theorem exact_cost (h : Schedule p n u a b) (t : ℚ) :
    cost p u (fun i => t * a i + b i) t = n * t^p := by
  let f (j : ℕ) := coef p u a (j+1) * t^(p-j)
  rw [affine_cost, expansion, expansion, mul_sum, ← sum_add_distrib]
  trans ∑ j ∈ range p, (f j - f (j+1))
  · exact sum_congr rfl fun j hj => term_pair h t j (mem_range.mp hj)
  rw [sum_range_sub']
  simp [f, high_zero, h.2.2.1]

end PowerSlots
