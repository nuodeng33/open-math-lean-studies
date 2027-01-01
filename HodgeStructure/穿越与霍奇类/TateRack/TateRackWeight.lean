import TateRackSlots
import Mathlib.Data.Nat.Choose.Sum

namespace TateRack

open Finset

def mass (n : ℕ) (t : ℝ) (k : ℕ) := (n.choose k : ℝ) * (t^2)^k

theorem positive_mass (n : ℕ) (t : ℝ) (k : ℕ) : 0 ≤ mass n t k := by
  unfold mass; positivity

theorem shifted (n : ℕ) (t : ℝ) (k : ℕ) :
    (↑(k+1):ℝ) * mass (n+1) t (k+1) = ↑(n+1) * t^2 * mass n t k := by
  have hc : ((k:ℝ)+1) * ((n+1).choose (k+1) : ℝ) = ((n:ℝ)+1) * n.choose k := by
    rw [mul_comm]
    exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm
  unfold mass
  push_cast
  rw [← mul_assoc, hc, pow_succ]
  ring

theorem binomial (n : ℕ) (t : ℝ) :
    ∑ k ∈ range (n+1), mass n t k = (1+t^2)^n := by
  rw [add_comm (1:ℝ), add_pow]
  refine sum_congr rfl fun k _ => ?_
  simp [mass, mul_comm]

end TateRack
