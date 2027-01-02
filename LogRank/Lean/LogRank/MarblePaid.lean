module

public import LogRank.MarbleScreen

/-! Sum all measured orders and add the terminal spectral tail. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Marble

open Real Finset Square.Fast.Brook
open scoped Classical
variable {K d h j N : ℕ} {J ρ ε δ b κ₀ κ₁ T t u : ℝ}

namespace Window

variable (x : Window K d h j N J ρ ε δ b κ₀ κ₁ t)
include x

theorem board :
    Cap (Virga.board K d h j ρ ε δ b (Virga.amp 1 κ₀ t) (Virga.amp 2 κ₁ t))
      (23*pad J - 2*J + phase J t) := by
  let B := 22*pad J - 2*J + phase J t
  have hx := x.bound_h.mul (Cap.exponential B)
  rw [Virga.board]
  refine (hx.cut (by positivity) ?_).weak ?_
  · refine le_trans (b := ∑ _s ∈ range (h+1), exp B) ?_ ?_
    · refine sum_le_sum fun s hs => ?_
      have hp := x.pair (Nat.le_of_lt_succ (mem_range.mp hs))
      rw [abs_of_nonneg hp.nonneg]
      exact hp.bound
    simp
  · unfold B
    linarith only

theorem tail_price : Cap (Iris.tail N t) (pad J - 10*J) := by
  have he := (x.small (by norm_num : (0:ℝ) ≤ 8) (by norm_num)).mul
    (Cap.exponential (-10*J))
  exact (he.cut (by unfold Iris.tail; positivity) (tail_decay x.last x.hi)).weak
    (by linarith only)

theorem paid : Cap (Virga.observer K d h j N ρ ε δ b κ₀ κ₁ t)
    (27*pad J - 2*J + phase J t) := by
  have he := (Cap.exponential _).weak x.ht
  have hv := x.base_pow (by norm_num : (0:ℝ) ≤ 25) (by norm_num) le_rfl
  have hu := x.base_pow (by norm_num : (0:ℝ) ≤ 51) (by norm_num) le_rfl
  have hc := x.bound_h.cut (Nat.cast_nonneg h) (le_add_of_nonneg_right zero_le_one)
  have hm := hv.mul (he.mul x.board)
  have ht := (hc.mul x.tail_price).mul (hu.mul (he.mul x.bound_h))
  have hs := x.plus (26*pad J - 2*J + phase J t) hm ht
    (by linarith only) (by linarith only [x.floor,x.pos,x.pad_pos])
  rw [Virga.observer,Virga.paid]
  exact (x.outer.mul hs).weak (by linarith only)

theorem discounted : Cap (Kelvin.discount (φ J) t *
    Virga.observer K d h j N ρ ε δ b κ₀ κ₁ t) (-(2095/1000)*J) := by
  rw [Kelvin.discount]
  refine ((Cap.exponential _).mul x.paid).weak ?_
  rw [pad,phase]
  linarith only [x.pos]

end Window

end LogRank.Marble
