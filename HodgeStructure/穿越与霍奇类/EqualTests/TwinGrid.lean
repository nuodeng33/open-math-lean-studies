import TwinValue

namespace LocalArity
open Finset Polynomial
noncomputable section
variable {R : Type*} [CommRing R] {x y : R} {k d n : ℕ}

theorem power_part {i j : ℕ} (x y : R) (h : i+j=k) :
    x^i*y^j ∈ pair x y ^ k := by
  rw [← h,pow_add]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (first _ _) _) (Ideal.pow_mem_pow (second _ _) _)

theorem bend_step (x y : R) (k i j : ℕ) (h : i+j=2*k+1) :
    x^i*y^j ∈ bentBox x y k * pair x y ^ k := by
  induction j generalizing i with
  | zero =>
    rw [pow_zero,mul_one,show i=k+1+k by omega,pow_add]
    exact Ideal.mul_mem_mul (first _ _) (Ideal.pow_mem_pow (first x y) _)
  | succ j ih =>
    by_cases hi : k+1 ≤ i
    · have he : i=k+1+(i-(k+1)) := by omega
      rw [he,pow_add,mul_assoc]
      exact Ideal.mul_mem_mul (first _ _) (power_part _ _ (by omega))
    have hj : k ≤ j := by omega
    have he : x^i*y^(j+1) = x^(i+1)*y^j + (y^k*(y-x))*(x^i*y^(j-k)) := by
      rw [mul_right_comm (y^k),mul_left_comm (y^k),← pow_add,Nat.add_sub_cancel' hj]
      ring
    rw [he]
    exact Ideal.add_mem _ (ih (i+1) (by omega))
      (Ideal.mul_mem_mul (second _ _) (power_part _ _ (by omega)))

theorem bent_le (x y : R) (k : ℕ) :
    pair x y ^ (2*k+1) ≤ bentBox x y k * pair x y ^ k := by
  intro a ha
  rw [← one_mul a]
  apply expand_pair ha
  intro i j he
  rw [one_mul]
  exact bend_step _ _ _ _ _ he

theorem bent_grid (x y : R) (h : d*(k+1)+2*k+1 ≤ n) :
    pair x y ^ n ≤ bentBox x y k ^ (d+1) := by
  apply le_trans (Ideal.pow_le_pow_right h)
  have ht : ∀ l : ℕ, pair x y ^ (l*(k+1)+k) ≤ bentBox x y k ^ l * pair x y ^ k := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      rw [show (l+1)*(k+1)+k = l*(k+1)+k+(k+1) by ring,pow_add,pow_succ (bentBox x y k) l]
      apply le_trans (Ideal.mul_mono ih le_rfl)
      rw [mul_assoc,←pow_add,show k+(k+1)=2*k+1 by omega,mul_assoc]
      exact Ideal.mul_mono le_rfl (bent_le x y k)
  have he := ht (d+1)
  rw [show (d+1)*(k+1)+k=d*(k+1)+2*k+1 by ring] at he
  exact he.trans Ideal.mul_le_left

end
end LocalArity
