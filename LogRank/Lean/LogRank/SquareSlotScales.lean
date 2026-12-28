module

public import LogRank.SquareSlotTransfer

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

/-- The cost of a preimage increases by 16 at each step.
The weight on the energy increases by 4. -/
def wt (j : ℕ) : ℝ := 4^j
def amp (j : ℕ) : ℝ := wt j ^ 2
def reg (j : ℕ) : ℝ := (amp j ^ 2)⁻¹

theorem wt_ge (j : ℕ) : 1 ≤ wt j := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4)
theorem wt_pos (j : ℕ) : 0 < wt j := lt_of_lt_of_le zero_lt_one (wt_ge j)
theorem wt_le_amp (j : ℕ) : wt j ≤ amp j := by
  rw [amp,sq]
  exact le_mul_of_one_le_left (wt_pos j).le (wt_ge j)

theorem amp_ge (j : ℕ) : 1 ≤ amp j := (wt_ge j).trans (wt_le_amp j)
theorem amp_pos (j : ℕ) : 0 < amp j := (wt_pos j).trans_le (wt_le_amp j)
theorem reg_pos (j : ℕ) : 0 < reg j := inv_pos.mpr (sq_pos_of_pos (amp_pos j))

theorem wt_succ (j : ℕ) : wt (j+1) = 4*wt j := pow_succ' _ _
theorem amp_succ (j : ℕ) : amp (j+1) = 16*amp j := by rw [amp,wt_succ,amp]; ring
theorem reg_succ (j : ℕ) : 256*reg (j+1) = reg j := by
  rw [reg,amp_succ,mul_pow,mul_inv,← mul_assoc,reg]
  norm_num

theorem reg_decr (j : ℕ) : reg (j+1) ≤ reg j := by linarith [reg_succ j,reg_pos (j+1)]

theorem reg_amp (j : ℕ) : reg j * amp j ^ 2 = 1 :=
  inv_mul_cancel₀ (sq_pos_of_pos (amp_pos j)).ne'

theorem boundary {ε : ℝ} (he : 0 < ε) : ∃ N, 1 ≤ wt N * ε := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (1 / ε) (by norm_num : (1:ℝ) < 4)
  exact ⟨N,((div_lt_iff₀ he).mp hN).le⟩

theorem geometric_tail (w A : ℕ → ℝ) {b : ℝ} {N : ℕ} (hb : 0 ≤ b)
    (hw : ∀ m, 0 < w m) (hr : ∀ m, 4*w (m+1) ≤ w m)
    (hN : A N ≤ b*w N) (hs : ∀ m, m < N → A m ≤ 2*(A (m+1)+b*w m))
    (m : ℕ) (hm : m ≤ N) :
    A m ≤ 4*b*w m := by
  induction hm using Nat.decreasingInduction with
  | self => exact hN.trans (by nlinarith [mul_nonneg hb (hw N).le])
  | of_succ j hj ih =>
    have he := mul_le_mul_of_nonneg_left (hr j) hb
    linarith [hs j hj]

theorem slow_decay (m : ℕ) : 4*(reg (m+1)*amp (m+1)) ≤ reg m * amp m := by
  rw [amp_succ,← reg_succ m]
  nlinarith only [mul_pos (reg_pos (m+1)) (amp_pos m)]

theorem fast_decay (m : ℕ) : 4*(reg (m+1)*wt (m+1)) ≤ reg m * wt m := by
  rw [wt_succ,← reg_succ m]
  nlinarith only [mul_pos (reg_pos (m+1)) (wt_pos m)]

end LogRank.Square
