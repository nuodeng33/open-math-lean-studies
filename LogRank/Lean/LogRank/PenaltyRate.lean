module

public import LogRank.PenaltyStability

/-! Control of the error rate at the same time as all three ranks,
using the more favorable color before and after restriction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Correlation

open Finset LogRank.Positive
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {b : Bool} {a D d K p : ℕ} {ε : ℝ}

theorem majority (f : X → Y → Bool) : ∃ b, rate f b univ univ ≤ 1/2 := by
  obtain ⟨b,hh⟩ := SparsePhase.minority f
  refine ⟨b,?_⟩
  rw [rate,card_univ,card_univ,div_le_div_iff₀ (by positivity) (by norm_num)]
  unfold SparsePhase.SparseAt at hh
  simp only [mul_one] at hh
  rw [one_mul,mul_comm]
  exact_mod_cast hh

theorem Optimum.err (h : Optimum f b ε a d D univ univ)
    (A : Finset X) (B : Finset Y) (c : Bool) (ha : A.Nonempty) (hb : B.Nonempty) :
    vol A B * (max ε (rate f b univ univ))^a ≤
    vol (univ : Finset X) (univ : Finset Y) * (max ε (rate f c A B))^a := by
  have ht := h A B c ha hb
  rw [full_cost] at ht
  have hc : 0 < (stableCost f d:ℝ) := Nat.cast_pos.mpr (stableCost_pos _ _)
  have hs : stableCost (block f A B) d ≤ stableCost f d :=
    stableCost_restrict f d _ _
  have he : 0 ≤ max ε (rate f c A B) := le_max_of_le_right (by unfold rate; positivity)
  have hv := vol_pos (univ_nonempty (α := X)) (univ_nonempty (α := Y))
  apply le_of_mul_le_mul_right _ (pow_pos (pow_pos hc D) (a+1))
  exact ht.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hs) _) _) (by positivity))

theorem Optimum.half (h : Optimum f b ε a d D univ univ) (ha : 0 < a) (he : ε ≤ 1/2) :
    2*rate f b univ univ ≤ 1 := by
  obtain ⟨c,hc⟩ := majority f
  have ht := h.err _ _ c univ_nonempty univ_nonempty
  have hh := le_of_mul_le_mul_left ht (vol_pos univ_nonempty univ_nonempty)
  have hp := hh.trans (pow_le_pow_left₀ (le_max_of_le_right
    (by unfold rate; positivity)) (max_le he hc) _)
  have hu := le_of_pow_le_pow_left₀ ha.ne' (by norm_num : (0:ℝ) ≤ 1/2) hp
  linarith only [(le_max_right _ _).trans hu]

theorem Optimum.cal (h : Optimum f b ε (exponent K p) d D univ univ)
    (hε : 0 < ε) (ha : 0 < exponent K p) (he : ε ≤ 1/2)
    (hs : 2*ε ≤ rate f b univ univ) :
    Calibrated f b K p (rate f b univ univ) := by
  have hp : 0 < rate f b univ univ := by linarith
  refine ⟨hp,h.half ha he,rfl,fun A B hA hB => ?_⟩
  have hu := h.err A B b hA hB
  unfold vol at hu
  rw [card_univ,card_univ,max_eq_right (show ε ≤ rate f b univ univ by linarith)] at hu
  apply le_of_mul_le_mul_right _ (pow_pos hp (exponent K p))
  apply hu.trans
  rw [mul_assoc ((Fintype.card X:ℝ)*Fintype.card Y),← mul_pow,
    max_mul_of_nonneg _ _ hp.le,div_mul_cancel₀ _ hp.ne']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_of_le_left hε.le)
    (max_le_max (by linarith) le_rfl) _) (by positivity)

end LogRank.Correlation
