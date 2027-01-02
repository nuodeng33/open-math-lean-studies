module

public import LogRank.JadeTape

/-! Split the inverse filter between the contractive output and its bounded preimage. No regularity of the singular axes is required. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jade

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
variable {Z : Type} [Fintype Z] {d k n s j N m : ℕ}
    {f u v : Coef Z d} {P H B C : Op Z d} {R L X η ξ t : ℝ}


def free (R : ℝ) (j : ℕ) := if j = 0 then 1 + 1/R else 1

def late (R : ℝ) (j : ℕ) := if j = 0 then 0 else 16^j/R

theorem free_cost (hr : 1 ≤ R) (u : Coef Z d) (N : ℕ) :
    Cost (diagonal (fun i => free R (band u N i))) (2^2) := by
  have hp : 0 < R := zero_lt_one.trans_le hr
  apply rate_diagonal
  intro i
  unfold free
  split
  · rw [abs_of_pos (by positivity)]
    linarith only [(div_le_one hp).mpr hr]
  norm_num

theorem late_cost (hr : 0 < R) (u : Coef Z d) (N : ℕ) :
    Cost (diagonal (fun i => late R (band u N i)) * ((Q u)ᵀ * kernel u)) ((16/R)^2) := by
  refine band_residual u N (fun _ hi => ite_eq_left hi) ?_
  intro i hi
  rw [late,ite_eq_right hi.ne',abs_of_pos (by positivity),
    show (16:ℝ)^band u N i = 16^(band u N i - 1) * 16 by rw [← pow_succ, Nat.sub_add_cancel hi]]
  exact le_of_eq (by ring)

theorem unmask (hr : 0 < R) (u : Coef Z d) (N : ℕ) :
    dial u N R * (diagonal (fun i => free R (band u N i)) +
      diagonal (fun i => late R (band u N i))) = 1 := by
  rw [dial,diagonal_add,diagonal_mul_diagonal,← diagonal_one]
  congr 1
  funext i
  simp only [veil,free,late]
  split
  next hi => rw [hi,pow_zero]; field_simp; ring
  field_simp

end LogRank.Jade
