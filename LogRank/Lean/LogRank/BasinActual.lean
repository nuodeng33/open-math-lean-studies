module

public import LogRank.BasinIter
public import LogRank.BasinScale

/-! The window decomposition applied to the actual positive branches. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
namespace Fire

variable {Z : Type} [Fintype Z] {D d N : ℕ} {u : Coef Z D} {L s t : ℝ}

variable {Y : FieldOf (Key Z D)} {H : Key Z D → FieldOf (Key Z D)}

theorem actual_windows (hu : central u) (hd : 0 < d) (hL : 0 < L)
    (ht : t ≤ bandTime (N+1)) {n : ℕ} (hn : n < d) :
    WindowBounds (rawInv (changeProduct (Q u)) (timeW u N t) n)
      (nozzle (√(d:ℝ)*L) (timeV u N t))
      (fun i => timeW u N t i * timeV u N t i)
      (timeB u N t) (timeG u N t) d L where
  degree := hd
  length := Nat.succ_pos n
  fits := hn
  scale := hL
  cost := rawInv_cost (changeProduct_cost (Q_right u)) (timeW_abs u ht) n
  output := both_abs u ht
  base := fun i => (b_pos (band u N i) t).le
  upper := fun i => b_le (band u N i) t
  weight := fun i => (g_pos (band u N i) t).le
  tape := nozzle_bound (fun i => V_lower (band u N i) t) hd hL
  turn := fun hs hk hsd => reversed_cost hu hk hs hsd ht n

theorem window_actual_sum (hu : central u) (hd : 0 < d) (hL : 0 < L)
    (p : ℕ) (hs : 2 ≤ windowScale L p)
    (hm : (d:ℝ) ≤ ((windowScale L p)^2)^(16^(p+1)))
    (ht : t ≤ bandTime (N+1))
    (hy : Within d Y) (hh : ∀ i, Within (d-1) (H i)) :
    |bracket d Y (∑ n ∈ range d, actual u d L N t H n)| ≤
      ((2:ℝ)^160)⁻¹ * √(sqMean d Y + load d (timeG u N t) Y) * √(vsq d H) := by
  rw [bracket_sum_right]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (window_sum_fee hL p hs d) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _))
  rw [Finset.sum_mul,Finset.sum_mul]
  refine sum_le_sum fun n hn => ?_
  have w := actual_windows hu hd hL ht (mem_range.mp hn)
  refine (w.all hs p hm hy hh).trans_eq ?_
  rw [costUnit]
  ring

end Fire
end LogRank.Square.Fast.Brook
