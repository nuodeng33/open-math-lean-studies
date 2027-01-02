module

public import LogRank.BrookRatesProbe

/-! A summable order-one filter at every positive scale. The length of the spectral clock costs nothing. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jade

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
variable {Z : Type} [Fintype Z] {d k n s j N m : ℕ}
    {f u v : Coef Z d} {P H B C : Op Z d} {R L X η ξ t : ℝ}


def veil (R : ℝ) (j : ℕ) := R / (R + 16^j)

theorem veil_pos (hr : 0 < R) (i : ℕ) : 0 < veil R i := by unfold veil; positivity

theorem veil_le (hr : 0 < R) (i : ℕ) : veil R i ≤ 1 := by
  rw [veil,div_le_one (by positivity)]
  exact le_add_of_nonneg_right (by positivity)

theorem drop (hr : 0 < R) (i : ℕ) :
    veil R i ^ 2 * 16^i ≤ 2*R*veil R i - 2*R*veil R (i+1) := by
  unfold veil
  rw [pow_succ (16:ℝ) i]
  have hx : 0 < (16:ℝ)^i := by positivity
  generalize (16:ℝ)^i = x at hx ⊢
  field_simp
  nlinarith only [hr,hx]

theorem total (hr : 0 < R) (p : ℕ) :
    ∑ i ∈ range p, veil R i ^ 2 * 16^i ≤ 2*R := by
  refine (sum_le_sum fun i _ => drop hr i).trans ?_
  rw [sum_range_sub' (fun i => 2*R*veil R i)]
  exact (sub_le_self _ (mul_nonneg (by positivity) (veil_pos hr _).le)).trans
    (mul_le_of_le_one_right (by positivity) (veil_le hr _))

end LogRank.Jade
