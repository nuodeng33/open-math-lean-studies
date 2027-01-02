module

public import LogRank.JadeTape

/-! A linear preimage price for a whole tensor power, with the terminal band included. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jade

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
variable {Z : Type} [Fintype Z] {d k n s j N m : ℕ}
    {f u v : Coef Z d} {P H B C : Op Z d} {R L X η ξ t : ℝ}


theorem on_tape (hr : 0 < R) (hs : 1 ≤ s)
    (H : Op Z d) (u f : Coef Z d) (N : ℕ) (y : Tape (Key Z d) s) :
    read (H * dial u N R) f s y ^ 2 ≤
      ∑ j ∈ range (N+2), 4^s * veil R j ^ 2 *
        read (H * bandDial u N (bandTime j)) f s y ^ 2 := by
  obtain ⟨j,hj,h⟩ := latest hr u N hs y
  apply le_trans _ (single_le_sum (f := fun j => 4^s * veil R j ^ 2 *
      read (H * bandDial u N (bandTime j)) f s y ^ 2)
    (fun _ _ => by positivity) (show j ∈ range (N+2) from mem_range.mpr (by omega)))
  rw [dial,bandDial,read_diagonal,read_diagonal,mul_pow,mul_pow _ (read H f s y),
    mul_comm ((4:ℝ)^s),← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

theorem dial_read (hr : 0 < R) (hs : 1 ≤ s) (hx : 0 ≤ X)
    (ha : ∀ j ≤ N+1,
      L^(2*s) * en (read (H * bandDial u N (bandTime j)) f s) ≤ 16^j * X) :
    L^(2*s) * en (read (H * dial u N R) f s) ≤ 4^s * (2*R) * X := by
  have hl : 0 ≤ L^(2*s) := by rw [pow_mul]; positivity
  rw [en_sum]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => on_tape hr hs H u f N y) hl).trans
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (total hr (N+2)) (by positivity : (0:ℝ) ≤ 4^s)) hx)
  rw [mul_sum,mul_sum,sum_mul]
  refine sum_le_sum fun j hj => ?_
  simp only [← mul_sum,← en_sum]
  rw [mul_left_comm, mul_assoc ((4:ℝ)^s) (veil R j ^ 2 * 16^j),mul_assoc (veil R j ^ 2),
    ← mul_assoc ((4:ℝ)^s)]
  exact mul_le_mul_of_nonneg_left (ha j (by have := mem_range.mp hj; omega)) (by positivity)

end LogRank.Jade
