import WordOperator
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace WordOperator

variable {ι : Type*}

def block (σ : ι → ι) (m c : ℤ) (v : ℕ → ι → ℤ) (n : ℕ) : ι → ℤ :=
  ∑ j ∈ Finset.range (n+1), m^(n-j) • liftStep σ m c j (v j)

variable (σ : ι → ι) (m c : ℤ) (v : ℕ → ι → ℤ)

theorem block_zero : block σ m c v 0 = v 0 := by
  simp [block, liftStep]

theorem block_succ (n : ℕ) :
    block σ m c v (n+1) = m • block σ m c v n + liftStep σ m c (n+1) (v (n+1)) := by
  unfold block
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_smul, Finset.smul_sum]
  apply congrArg (fun y => y + liftStep σ m c (n+1) (v (n+1)))
  apply Finset.sum_congr rfl
  intro i hi
  have hh := Finset.mem_range.mp hi
  rw [show n+1-i = n-i+1 by omega, pow_succ', smul_smul]

def Guard (n : ℕ) : Prop :=
  ∀ (d : ℤ), 0 < d → ∀ w : ι → ℤ,
     liftStep σ m c n w = d • block σ m c v n → ∀ i, |w i| < c*d

variable [Fintype ι] {m c v}

theorem descend (hm : 0 < m) (hc : 0 < c) (n : ℕ)
    (prev : Guard σ m c v n) {d : ℤ} (hd : 0 < d) (w : ι → ℤ)
    (he : liftStep σ m c (n+1) w = d • block σ m c v (n+1)) :
    ∀ i, |w i - d * v (n+1) i| < d := by
  have hstep : liftStep σ m c n (step σ m c (w - d • v (n+1))) =
      (d*m) • block σ m c v n := by
    change liftStep σ m c (n+1) (w - d • v (n+1)) = _
    rw [lift_sub, lift_smul, he, block_succ, smul_add, smul_smul, add_sub_cancel_right]
  have h := prev (d*m) (mul_pos hd hm) _ hstep
  have hh := retreat σ hm hc (w - d • v (n+1)) (l := d) (by
    intro i
    rw [show m*c*d = c*(d*m) by ring]
    exact h i)
  simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hh

theorem guarded (hm : 0 < m) (hc : 0 < c) (n : ℕ)
    (hv : ∀ j ≤ n, ∀ i, |v j i| < c) :
    Guard σ m c v n := by
  induction n with
  | zero =>
    intro d hd w hw i
    rw [block_zero, liftStep] at hw
    rw [hw, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hd, mul_comm c d]
    exact mul_lt_mul_of_pos_left (hv 0 le_rfl i) hd
  | succ n ih =>
    intro d hd w hw i
    have hguard := ih (fun j hj => hv j (by omega))
    have he := descend σ hm hc n hguard hd w hw i
    have ht := abs_add_le (w i - d * v (n+1) i) (d * v (n+1) i)
    rw [sub_add_cancel, abs_mul, abs_of_pos hd] at ht
    have hu : |v (n+1) i| ≤ c-1 := by
      have := hv (n+1) le_rfl i
      omega
    have hdv := mul_le_mul_of_nonneg_left hu hd.le
    linarith only [he, ht, hdv]

end WordOperator
