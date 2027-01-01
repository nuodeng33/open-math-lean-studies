module

public import LogRank.FrostSketch

/-! Transfer the initial sketch and its price to the smaller descent base. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frost

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression MatchScale
variable {d p t a e r : ℕ}


variable {b : ℕ}

theorem sketch_price (h : Room d (e*(8*d)+2*d*(8*d)) b)
    (ht : t = b^(8*d)) (hr : r ≤ t^e) :
    rankPrice r (t^d) ^ length d ≤
      (b:ℝ)^(9*MatchScale.height d (e*(8*d)+2*d*(8*d))) := by
  have hr' : r * t^(2*d) ≤ b^(e*(8*d)+2*d*(8*d)) := by
    refine (Nat.mul_le_mul_right _ hr).trans_eq ?_
    rw [ht,← pow_mul,← pow_mul,← pow_add]
    congr 1
    ring
  have hh : rankPrice r (t^d) = 2*((↑(r*t^(2*d)):ℝ))^2 := by
    unfold rankPrice
    push_cast
    rw [mul_pow,← pow_mul,← pow_mul]
    ring
  have hb : 1 ≤ (b:ℝ) := by exact_mod_cast h.pos
  apply le_trans _ (MatchScale.rank_bound h hr')
  apply pow_le_pow_left₀ (by unfold rankPrice; positivity)
  rw [hh,rankPrice,Nat.cast_pow]
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_le_pow₀ hb))

end LogRank.Frost
