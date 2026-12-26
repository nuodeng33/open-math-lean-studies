module

public import TR03.Packing
public import TR03.LayerCarry
public import TR03.RankTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Lower bounds from every real cofactor layer. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03

variable {n k m d : ℕ}

/-- Choose the contraction rank freely, without changing the positive-spectrum
definition or exchanging the adversary and the selector. -/
theorem rank_bound (hn : k+m=n) (hd : 1 ≤ d) (hdm : d ≤ m) :
    3*(d:ℝ)*(k+1:ℝ)/((k+(d:ℝ))*(d+2:ℝ)) ≤ R n k := by
  apply rank_transfer hn hd hdm
  apply layer_carry hd hdm
  intro ι _ _ P hp ht
  exact Cof.layer_bound hd hp ht

theorem rank_estimate (hd : 1 ≤ d) (hk : d*d ≤ k) (hm : k+d ≤ n) :
    3-9/(d:ℝ) ≤ R n k := by
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hk' : (d:ℝ)*d ≤ k := by exact_mod_cast hk
  have hn : k+(n-k)=n := by omega
  refine le_trans ?_ (rank_bound hn hd (by omega))
  have hp := mul_le_mul_of_nonneg_left hk' hd'.le
  have hu := Nat.cast_nonneg (α := ℝ) k
  field_simp
  linarith only [hp,hd',hu,sq_nonneg (d:ℝ)]

/-- A uniform statement as both k and n-k increase.
This places a lower bound on the lower limit without asserting convergence. -/
theorem approaches_three {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k n : ℕ, N ≤ k → k + N ≤ n → 3-ε < R n k := by
  obtain ⟨d,hd⟩ := exists_nat_gt (9/ε)
  have hp : 0 < (d:ℝ) := lt_trans (by positivity) hd
  have hd' : 1 ≤ d := Nat.cast_pos.mp hp
  refine ⟨d*d+d,fun k n hk hn => ?_⟩
  have hc := (div_lt_iff₀ hε).mp hd
  have he : 9/(d:ℝ) < ε := (div_lt_iff₀ hp).mpr (by linarith)
  exact lt_of_lt_of_le (by linarith only [he]) (rank_estimate hd' (by omega) (by omega))

end TR03
