module

public import LogRank.ParityBias
public import LogRank.ParityHits
public import LogRank.EvenLengths
public import LogRank.EvenPrice

/-! An upper bound on the parity moment for the full four-input construction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ParityGrid

open Finset Grid Signal FourTree LogRank.Positive
variable {n t m q N k u : ℕ} {X Y I : Type}


open LogRankConjecture

theorem panel_bound (ht : 0 < t) (hs : t ≤ 3^n*u) (hq : alphabet n t (2*u) ≤ q) :
    (2:ℝ)^(t*t) * moment (address n q) t ≤ (2:ℝ)^t := by
  unfold moment
  rw [← avg_mul_left]
  exact (avg_le (fun c => mean_collision c hs)).trans (hits_moment ht hq)

def table (n : ℕ) := address n (letters n)

theorem price_upper (n : ℕ) :
    (2:ℝ)^(side n * side n) * moment (table n) (side n) ≤ 2^(side n) :=
  panel_bound (u := 2*(n+1)) (side_pos n) le_rfl le_rfl

theorem power_gap {x : ℝ} (ht : 0 < t)
    (hc : 1 ≤ (2:ℝ)^((k+1)*t)*x)
    (hs : (2:ℝ)^(t*t)*x ≤ 2^t) :
    t ≤ k+2 := by
  have hl : (2:ℝ)^(t*t) ≤ 2^((k+2)*t) := by
    calc
      _ ≤ (2:ℝ)^(t*t) * (2^((k+1)*t)*x) := le_mul_of_one_le_right (by positivity) hc
      _ = (2:ℝ)^((k+1)*t) * (2^(t*t)*x) := mul_left_comm _ _ _
      _ ≤ (2:ℝ)^((k+1)*t) * 2^t := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by rw [← pow_add,show (k+1)*t+t = (k+2)*t by ring]
  have hn := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp hl
  exact Nat.le_of_mul_le_mul_right hn ht

theorem cost_lower (n : ℕ) : side n ≤ detCommComplexity (table n) + 2 := by
  let _ : Nonempty (Fin (letters n)) := ⟨⟨0,letters_pos n⟩⟩
  exact power_gap (side_pos n) (protocol_price (table n) (side_even n)) (price_upper n)

end LogRank.ParityGrid
