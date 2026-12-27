module

public import LogRank.BlockRetention

/-! Run the weak-edge argument on every sufficiently large
restriction. Keep the rank parameter of the original table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Coupling

open Unified LogRank.Positive Finset
variable {I : Type} [Fintype I] {g : I → I → Bool} {H a b : ℕ}

theorem no_side (h : Guard g H) (hs : Function.swap g = g)
    (S T : Finset I) (hu : Fintype.card I ≤ 2^a*S.card)
    (hv : Fintype.card I ≤ 2^a*T.card) (hc : a+b ≤ price H) :
    ¬ Drop (block g S T) (bitMatrix g).rank b := by
  rintro ⟨A,hA,ht⟩
  have ha : Fintype.card I ≤ 2^(price H)*(ambient A).card := by
    rw [Fintype.card_coe] at hA
    rw [stable_ambient_card]
    apply (hu.trans (Nat.mul_le_mul_left _ hA)).trans
    rw [← Nat.mul_assoc,← pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hc)
  have hb := hv.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (by decide : 0 < 2) (show a ≤ price H by omega)))
  exact (big_box h hs (ambient A) T ha hb).not_ge ((ambient_strip g T A).trans ht)

theorem no_block [Nonempty I] (h : Guard g H) (hs : Function.swap g = g)
    (S T : Finset I) (hu : Fintype.card I ≤ 2^a*S.card)
    (hv : Fintype.card I ≤ 2^a*T.card) (ha : a ≤ 16*H) :
    ¬ Edge (block g S T) (2*H) (2*H) (cap (2*H) (2*H) (bitMatrix g).rank) := by
  have hp := h.pos
  have hr := h.large
  let _ := (card_pos.mp (Nat.pos_of_mul_pos_left ((Fintype.card_pos (α := I)).trans_le hu))).to_subtype
  let _ := (card_pos.mp (Nat.pos_of_mul_pos_left ((Fintype.card_pos (α := I)).trans_le hv))).to_subtype
  have hc : a+((2*H+3+2*H)*Positive.degree (2*H) (bitMatrix g).rank+6) ≤ price H := by
    have hd := degree_small (by omega) (h.height.trans (show H ≤ 2*H by omega))
    have hx := (Nat.mul_le_mul (show 2*H+3+2*H ≤ 7*H by omega) hd).trans_eq
      (show 7*H*(4*(2*H)^2)=112*H^3 by ring)
    have hy := Nat.pow_le_pow_right hp (by decide : 3 ≤ 6)
    have hz := Nat.pow_le_pow_right hp (by decide : 1 ≤ 6)
    rw [pow_one] at hz
    unfold price
    omega
  intro e
  rcases e.drop (Nat.mul_pos (by decide) hp) (by omega) (rank_pullInputs g (Subtype.val : ↥S → I)
    (Subtype.val : ↥T → I)) with hx|hy
  · exact no_side h hs S T hu hv hc hx
  have he : Function.swap (block g S T) = block g T S := by
    change block (Function.swap g) T S = _
    rw [hs]
  exact no_side h hs T S hv hu hc (he ▸ hy)

end LogRank.Coupling
