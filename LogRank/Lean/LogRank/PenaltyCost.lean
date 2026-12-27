module

public import LogRank.PenaltyRate

/-! The total area price. Only the original rank cap, the feature
degree and the two penalties occur in the estimate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Correlation

open Finset LogRank.Positive
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {b : Bool} {a D d R : ℕ}
    {S : Finset X} {T : Finset Y}

theorem Optimum.area (h : Optimum f b (floorRate R) a d D S T)
    (hs : S.Nonempty) (ht : T.Nonempty) (hr : 0 < R) :
    Fintype.card X*Fintype.card Y ≤
      (4*R)^a * (stableCost f d)^(D*(a+1)) * (S.card*T.card) := by
  let _ := hs.to_subtype
  let _ := ht.to_subtype
  have hz : 0 < floorRate R := by unfold floorRate; positivity
  have he : floorRate R ≤ 1 := inv_le_one_of_one_le₀
    (by linarith only [(show (1:ℝ) ≤ R by exact_mod_cast hr)])
  obtain ⟨c,hm⟩ := majority f
  have hh := h _ _ c univ_nonempty univ_nonempty
  rw [full_cost] at hh
  have hp : (1:ℝ) ≤ stableCost (block f S T) d := by
    exact_mod_cast stableCost_pos (block f S T) d
  have hu : vol (univ : Finset X) (univ : Finset Y)*(floorRate R)^a ≤
      vol S T * ((stableCost f d:ℝ)^D)^(a+1) := by
    apply le_trans _ (hh.trans _)
    · apply le_trans _ (le_mul_of_one_le_right (by unfold vol; positivity)
        (one_le_pow₀ (one_le_pow₀ hp)))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le (le_max_left _ _) _)
        (vol_pos univ_nonempty univ_nonempty).le
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (vol_pos hs ht).le
      (pow_le_one₀ (le_max_of_le_left hz.le) (max_le he (by linarith)))) (by positivity)
  rw [floorRate,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),
    ← pow_mul,mul_comm _ ((4*(R:ℝ))^a),mul_comm (vol S T),← mul_assoc] at hu
  unfold vol at hu
  rw [card_univ,card_univ] at hu
  exact_mod_cast hu

def loss (a d D R : ℕ) := (2+height R)*a + height R*(2*d+1)*(D*(a+1))

theorem Optimum.large (h : Optimum f b (floorRate R) a d D S T)
    (hs : S.Nonempty) (ht : T.Nonempty) (hr : 0 < R) (hf : (bitMatrix f).rank ≤ R) :
    Fintype.card X*Fintype.card Y ≤ 2^loss a d D R * (S.card*T.card) := by
  apply (h.area hs ht hr).trans
  rw [loss,pow_add,pow_mul 2 (2+height R),pow_mul 2 (height R*(2*d+1)),pow_mul 2 (height R)]
  refine Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ _)
    (Nat.pow_le_pow_left ?_ _))
  · rw [pow_add]
    exact Nat.mul_le_mul_left _ (lt_two_height _).le
  exact (stableCost_upper f d).trans
    (Nat.pow_le_pow_left ((Nat.add_le_add_right hf 1).trans (lt_two_height R)) _)

end LogRank.Correlation
