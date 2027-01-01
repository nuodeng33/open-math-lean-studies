import PowerSlotsSchedule

namespace PowerSlots

open Finset

theorem add_terms (u t : ℚ) (p : ℕ) : (t+u)^p - t^p =
    ∑ j ∈ range p, (p.choose (j+1) : ℚ) * u^(j+1) * t^(p-(j+1)) := by
  rw [add_comm t u, add_pow, sum_range_succ']
  simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
    Nat.sub_zero, add_sub_cancel_right]
  apply sum_congr rfl
  intro j _
  ring

variable {ι : Type} [Fintype ι]

def cost (p : ℕ) (u a : ι → ℚ) (t : ℚ) : ℚ :=
  ∑ i, a i * ((t + u i)^p - t^p)

theorem expansion (p : ℕ) (u a : ι → ℚ) (t : ℚ) :
    cost p u a t = ∑ j ∈ range p, coef p u a (j+1) * t^(p-(j+1)) := by
  unfold cost
  simp_rw [add_terms, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  unfold coef moment
  rw [mul_sum, sum_mul]
  apply sum_congr rfl
  intro i _
  ring

theorem affine_cost (p : ℕ) (u a b : ι → ℚ) (t : ℚ) :
    cost p u (fun i => t * a i + b i) t = t * cost p u a t + cost p u b t := by
  unfold cost
  simp_rw [add_mul, sum_add_distrib, mul_sum, mul_assoc]

end PowerSlots
