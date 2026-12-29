module

public import LogRank.PhaseGramLimit
public import LogRank.PhaseGramKernel

/-! Exact finite product decompositions, including unequal Gaussian scales. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PhaseGram

open Matrix Finset

variable {X Y I : Type} [Fintype I]

theorem sum_direction (s t : ℝ) (p q u v : I → ℝ) :
    (∑ k, direction (s*p k) (t*q k) (s*u k) (t*v k)) =
      ↑(s^2 * (p ⬝ᵥ u) + t^2 * (q ⬝ᵥ v)) +
        ↑(s*t * (p ⬝ᵥ q - u ⬝ᵥ v)) * Complex.I := by
  simp only [direction, dotProduct, sum_add_distrib, ← sum_mul, ← Complex.ofReal_sum]
  congr 2
  · rw [mul_sum, mul_sum]
    congr 1 <;> exact sum_congr rfl fun _ _ => by ring
  · rw [mul_sub, sum_sub_distrib, mul_sum, mul_sum]
    congr 2 <;> exact sum_congr rfl fun _ _ => by ring

variable [Fintype X] [Fintype Y]

theorem phase_sep (s t : ℝ) (a : X → I → ℝ) (b : Y → I → ℝ) :
    Separable (phase (s^2) (t^2) (s*t) a b) := by
  have hp := (exp_sum_sep univ (fun i k => s * a i k) (fun j k => t * b j k)).transposeSecond
  have h := hp.smul (Real.exp_pos (-(s^2 + t^2))).le
  convert h using 1
  ext u v
  simp only [phase, kernel, Matrix.of_apply, Matrix.smul_apply, transposeSecond,
    sum_direction, Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add]
  rw [dotProduct_comm (b v.2) (b u.2)]
  congr 1
  push_cast
  ring

theorem phase_more_sep (s t r : ℝ) (a : X → I → ℝ) (b : Y → I → ℝ) :
    Separable (phase (s^2) (t^2 + r^2) (s*t) a b) := by
  have hp := (phase_sep s t a b).hadamard (phase_sep 0 r a b)
  convert hp using 1
  ext u v
  simp only [Matrix.hadamard_apply, phase, kernel, Matrix.of_apply, Complex.ofReal_exp,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_sep_of_le {m n c : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hc : c^2 ≤ m*n)
    (a : X → I → ℝ) (b : Y → I → ℝ) :
    Separable (phase m n c a b) := by
  rcases hm.eq_or_lt with he | hp
  · have hz : c = 0 := by
      rw [← he, zero_mul] at hc
      nlinarith only [hc]
    rw [← he, hz]
    simpa [Real.sq_sqrt hn] using phase_sep 0 (Real.sqrt n) a b
  · let s := Real.sqrt m
    let t := c / s
    have hs : 0 < s := Real.sqrt_pos.2 hp
    have hs2 : s^2 = m := Real.sq_sqrt hm
    have hst : s*t = c := mul_div_cancel₀ c hs.ne'
    have ht : t^2 ≤ n := by
      rw [show t = c / s from rfl, div_pow, hs2, div_le_iff₀ hp, mul_comm n]
      exact hc
    have h := phase_more_sep s t (Real.sqrt (n-t^2)) a b
    rw [Real.sq_sqrt (sub_nonneg.mpr ht), add_sub_cancel, hs2, hst] at h
    exact h

omit [Fintype X] [Fintype Y] in
theorem transposeSecond_phase (m n c : ℝ) (a : X → I → ℝ) (b : Y → I → ℝ) :
    transposeSecond (phase m n c a b) = Matrix.of fun (u v : X × Y) =>
      (kernel m n a b u v : ℂ) *
        Complex.exp (↑(c * (a u.1 ⬝ᵥ b u.2 - a v.1 ⬝ᵥ b v.2)) * Complex.I) := by
  ext u v
  simp only [transposeSecond, phase, kernel, Matrix.of_apply]
  rw [dotProduct_comm (b v.2) (b u.2)]

end LogRank.PhaseGram
