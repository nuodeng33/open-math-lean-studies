import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace WordOperator

variable {ι : Type*}

def step (σ : ι → ι) (m c : ℤ) (v : ι → ℤ) : ι → ℤ :=
  fun a => (1 + m * c) * v a - v (σ a)

theorem retreat [Fintype ι] (σ : ι → ι) {m c l : ℤ}
    (hm : 0 < m) (hc : 0 < c) (v : ι → ℤ)
    (h : ∀ i, |step σ m c v i| < m * c * l) : ∀ i, |v i| < l := by
  intro i
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ
    (fun x => |v x|) ⟨i, Finset.mem_univ _⟩
  have hle := ha (σ a) (Finset.mem_univ _)
  have hmc := mul_pos hm hc
  have hmul := abs_sub_abs_le_abs_sub ((1 + m * c) * v a) (v (σ a))
  rw [abs_mul, abs_of_pos (show (0:ℤ) < 1 + m * c by omega)] at hmul
  have hstep := h a
  unfold step at hstep
  apply lt_of_le_of_lt (ha i (Finset.mem_univ _))
  apply (mul_lt_mul_iff_of_pos_left hmc).mp
  linarith only [hle, hmul, hstep]


def liftStep (σ : ι → ι) (m c : ℤ) : ℕ → (ι → ℤ) → (ι → ℤ)
  | 0,v => v
  | n+1,v => liftStep σ m c n (step σ m c v)

variable (σ : ι → ι) (m c : ℤ)

theorem step_sub (u v : ι → ℤ) :
    step σ m c (u - v) = step σ m c u - step σ m c v := by
  ext i
  simp only [step, Pi.sub_apply]
  ring

theorem step_smul (d : ℤ) (v : ι → ℤ) :
    step σ m c (d • v) = d • step σ m c v := by
  ext i
  simp only [step, Pi.smul_apply, smul_eq_mul]
  ring

theorem lift_sub (n : ℕ) (u v : ι → ℤ) :
    liftStep σ m c n (u - v) = liftStep σ m c n u - liftStep σ m c n v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih => simp only [liftStep, step_sub, ih]

theorem lift_smul (n : ℕ) (d : ℤ) (v : ι → ℤ) :
    liftStep σ m c n (d • v) = d • liftStep σ m c n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp only [liftStep, step_smul, ih]

theorem lift_zero (n : ℕ) : liftStep σ m c n (0 : ι → ℤ) = 0 := by
  simpa using lift_smul σ m c n 0 0

end WordOperator
