module

public import LogRank.BrookFireRates
public import LogRank.BrookFirePositive
public import LogRank.BrookFireRoom

/-! The geometric bound for all positive branches at one instant. -/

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

def actual (u : Coef Z D) (d : ℕ) (L : ℝ) (N : ℕ) (t : ℝ)
    (H : Key Z D → FieldOf (Key Z D)) (n : ℕ) :=
  term (changeProduct (Q u)) (timeW u N t) (nozzle (√(d:ℝ)*L) (timeV u N t))
    (timeV u N t) (fun i => √(timeB u N t i)) H n

theorem actual_le (hu : central u) (hd : 0 < d) (hL : 0 < L)
    (hs : 1 ≤ s) (hsd : (d:ℝ) ≤ (s^2)^16)
    (ht : t ≤ bandTime (N+1)) (hy : Within d Y) (hh : ∀ i, Within (d-1) (H i))
    (n : ℕ) (hn : n < d) :
    |bracket d Y (actual u d L N t H n)| ≤
      3*(fee L s (n+1) * √(sqMean d Y + load d (timeG u N t) Y) * √(vsq d H)) := by
  have hc := rawInv_cost (changeProduct_cost (Q_right u)) (timeW_abs u ht) n
  have hv (i : Key Z D) : 1/2 ≤ timeV u N t i := V_lower _ _
  exact positive_branch hd hL hs hc (both_abs u ht)
    (fun i => (b_pos _ _).le) (fun i => b_le _ _) (fun i => (g_pos _ _).le)
    (nozzle_bound hv hd hL) (reversed_cost hu hd hs hsd ht n)
    (by omega) hn hy hh

theorem actual_sum (hu : central u) (hd : 2 ≤ d) (hL : 4 ≤ L)
    (hpow : fireConstant*(d:ℝ)^3 ≤ L^32) (ht : t ≤ bandTime (N+1))
    (hy : Within d Y) (hh : ∀ i, Within (d-1) (H i)) :
    |bracket d Y (∑ n ∈ range d, actual u d L N t H n)| ≤
      ((2:ℝ)^160)⁻¹ * √(sqMean d Y + load d (timeG u N t) Y) * √(vsq d H) := by
  obtain ⟨hs,hsd⟩ := room hd hL hpow
  have hL' : 0 < L := by linarith only [hL]
  rw [bracket_sum_right]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sum_fee hL' hs d) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _))
  rw [Finset.sum_mul,Finset.sum_mul]
  exact sum_le_sum fun n hn =>
    (actual_le hu (by omega) hL' hs hsd ht hy hh n (mem_range.mp hn)).trans_eq (by ring)

end Fire
end LogRank.Square.Fast.Brook
