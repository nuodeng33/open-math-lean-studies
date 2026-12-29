import CubicChoice
import Mathlib.Tactic.LinearCombination

namespace CubicBlocks

variable {M : Block} {d : ℤ}

theorem traceEq (h : Valid M d) : M 0 0 + M 1 1 + M 2 2 = d+1 := by
  let p := M 0 0 - M 0 2
  let q := M 0 1 - M 0 2
  let r := M 1 0 - M 1 2
  let s := M 1 1 - M 1 2
  have c0 := h.col 0
  have c1 := h.col 1
  have c2 := h.col 2
  rw [Fin.sum_univ_three] at c0 c1 c2
  have h1 := h.aug 0 0 2
  have h2 := h.aug 0 1 2
  simp only [err, Matrix.mul_apply, Fin.sum_univ_three] at h1 h2
  norm_num at h1 h2
  have a : p*p + q*r - p + 1 = 0 := by
    unfold p q r
    linear_combination h1 - M 0 2 * (c0 - c2)
  have b : q * (p + s - 1) = 0 := by
    unfold q p s
    linear_combination h2 - M 0 2 * (c1 - c2)
  rcases mul_eq_zero.mp b with b|b
  · rw [b] at a
    nlinarith [sq_nonneg (2*p-1)]
  · unfold p s at b
    omega

def form (t a b c k : ℤ) : Block :=
  Matrix.of ![![t+1-a, t-c-k, t-b+1+k], ![t-c+1+k, t+1-b, t-a-k],
    ![t-b-k, t-a+1+k, t+1-c]]

theorem recover {t : ℤ} (h : Valid M (2 + 3*t)) :
    ∃ a b c k : ℤ, a+b+c = 0 ∧ M = form t a b c k := by
  have t0 := traceEq h
  have r0 := h.row 0
  have r1 := h.row 1
  have r2 := h.row 2
  have c0 := h.col 0
  have c1 := h.col 1
  rw [Fin.sum_univ_three] at r0 r1 r2 c0 c1
  refine ⟨t+1-M 0 0,t+1-M 1 1,t+1-M 2 2,M 2 2-1-M 0 1,by omega,?_⟩
  refine block_ext (ext3 ?_ ?_ ?_) (ext3 ?_ ?_ ?_) (ext3 ?_ ?_ ?_)
  all_goals simp [form]
  all_goals omega

end CubicBlocks
