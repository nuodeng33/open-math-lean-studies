module

public import LogRank.JointPickPrices

/-! A hard subtable has the simultaneous selection property for all feature maps, chosen after the hard subtable. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointPick

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real
variable {t L s ε θ : ℝ}

variable {f : X → Y → Bool} {w : Bool} {S U : Finset X} {T V : Finset Y} {p : ℝ}
open Moment

variable [Fintype I] [Fintype J] {z : Matrix X I ℝ} {v : Matrix Y J ℝ}

open StatePick (merit view avg_bounded avg_rank log_scale from_log)

variable [Fintype X] [Fintype Y]

set_option exponentiation.threshold 2000

def threshold (k : ℕ) := ((2:ℝ)^(k+2))⁻¹

def Tests (f : X → Y → Bool) (k : ℕ) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (z : Matrix X I ℝ) (v : Matrix Y J ℝ),
    Bounded z k → Bounded v k →
    ∃ (w : Bool) (S : Finset X) (T : Finset Y), S.Nonempty ∧ T.Nonempty ∧
      Fintype.card X ≤ 2^(2*k^1410)*S.card ∧ Fintype.card Y ≤ 2^(2*k^1410)*T.card ∧
      Prepared (block f S T) (StatePick.rows z S) (StatePick.rows v T) w
        (level k) (threshold k) (precision k)

theorem force [Nonempty X] [Nonempty Y] (hk : 64 ≤ k) (hr : r ≤ 2^k)
    (h : Abundant.Balanced f (2^(8*k^1410)) (2*(r+1))) : Tests f k := by
  intro I J _ _ z v hz hv
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hb : 2*(r+1) ≤ 2^(k+2) := by
    rw [pow_succ',pow_succ']
    have := Nat.one_le_pow k 2 (by decide)
    omega
  have h₀ : 0 < threshold k := by unfold threshold; positivity
  have h₁ : threshold k ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have h₂ : 1 ≤ (2:ℝ)^(k+2)*threshold k :=
    (mul_inv_cancel₀ (by positivity)).ge
  apply choose_pair hz hv (by positivity) (by positivity) h₀ h₁ h₂
    (by unfold precision; positivity) (first_price hk) (second_price hk) (last_price hk)
  intro S T hs ht w
  have hS := Finset.card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hs))
  have hT := Finset.card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le ht))
  have hc : 2^(2*k^1410) ≤ 2^(8*k^1410) := Nat.pow_le_pow_right (by decide) (by omega)
  have he := h S T (hs.trans (Nat.mul_le_mul_right _ (hc.trans (Nat.le_mul_of_pos_left _
    (by decide : 0 < 8))))) (ht.trans (Nat.mul_le_mul_right _ hc)) w
  have hd := rate_lower (show 0 < 2*(r+1) by positivity) hS hT he
  apply le_trans _ hd
  unfold threshold
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity : 0 < ((2*(r+1):ℕ):ℝ))
    (by exact_mod_cast hb : ((2*(r+1):ℕ):ℝ) ≤ 2^(k+2))

end LogRank.JointPick
