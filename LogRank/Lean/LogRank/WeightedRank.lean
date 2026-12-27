module

public import LogRank.DensityCap

/-! Both orientations of the rank inequality matter even on a
symmetric table. The tested rectangle need not be principal. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Unified

open Dilute LogRank.Positive Exceptional Sparse Finset Matrix
variable {X : Type} [Fintype X] {g : X → X → Bool} {μ : X → X → ℝ}
    {H : ℕ}

theorem weighted_area (hμ : Smooth μ (cap H H (bitMatrix g).rank))
    (hm : mass μ = 1) (hr : 4 ≤ (bitMatrix g).rank) (hh : height (bitMatrix g).rank ≤ H)
    (S T : Finset X) (hb : 1 ≤ (2:ℝ)^(H^2)*box μ S T) :
    Fintype.card X * Fintype.card X ≤ 2^(price H)*(S.card*T.card) := by
  have hp := (height_pos _).trans_le hh
  have hx : area X X * box μ S T ≤
      ((cap H H (bitMatrix g).rank:ℕ):ℝ) * ((S.card:ℝ)*T.card) := by
    have hu (x y) := hμ x y
    simp_rw [hm,mul_one] at hu
    unfold box
    simp only [mul_sum]
    apply (sum_le_sum (s := S) (fun x _ => sum_le_sum (s := T) (fun y _ => hu x y))).trans_eq
    rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    ring
  have ha : area X X ≤
      (2:ℝ)^(H^2)*(cap H H (bitMatrix g).rank:ℝ)*((S.card:ℝ)*T.card) := by
    calc
      _ ≤ area X X * ((2:ℝ)^(H^2)*box μ S T) :=
        le_mul_of_one_le_right (by unfold area; positivity) hb
      _ = (2:ℝ)^(H^2)*(area X X*box μ S T) := mul_left_comm _ _ _
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hx (by positivity)
  have hn : 2^(H^2)*cap H H (bitMatrix g).rank ≤ 2^(price H) := by
    apply (Nat.mul_le_mul_left _ (cap_small hr hh)).trans
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have h₂ := Nat.pow_le_pow_right hp (by decide : 2 ≤ 6)
    have h₃ := Nat.pow_le_pow_right hp (by decide : 3 ≤ 6)
    unfold price
    omega
  unfold area at ha
  exact (show Fintype.card X * Fintype.card X ≤
    2^(H^2)*cap H H (bitMatrix g).rank * (S.card*T.card) by exact_mod_cast ha).trans
      (Nat.mul_le_mul_right _ hn)

def Heavy (g : X → X → Bool) (H : ℕ) (μ : X → X → ℝ) : Prop :=
  ∀ S T, 1 ≤ (2:ℝ)^(H^2)*box μ S T →
    2*budget H*(bitMatrix g).rank ≤
      2*budget H*(bitMatrix (block g S T)).rank + (bitMatrix g).rank

theorem Guard.heavy [Nonempty X] (h : Guard g H) (hs : Function.swap g = g)
    (hμ : Smooth μ (cap H H (bitMatrix g).rank)) (hm : mass μ = 1) :
    Heavy g H μ := by
  intro S T hb
  have hr := h.large
  have hd := weighted_area hμ hm (by omega) h.height S T hb
  have ha (U V : Finset X) (hu : Fintype.card X * Fintype.card X ≤
      2^(price H)*(U.card*V.card)) : Fintype.card X ≤ 2^(price H)*U.card := by
    apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := X))
    rw [Nat.mul_assoc]
    exact hu.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (card_le_univ _)))
  have hx := h.keep S (ha S T hd)
  have hy := h.keep T (ha T S (by rwa [Nat.mul_comm T.card]))
  have he : (bitMatrix (strip g S)).rank+(bitMatrix (strip g T)).rank ≤
      (bitMatrix g).rank + (bitMatrix (block g S T)).rank := by
    have ha := rank_cross (bitMatrix g) (Subtype.val : ↥S → X) (Subtype.val : ↥T → X)
    have ht : (bitMatrix (strip g T)).rank =
        ((bitMatrix g).submatrix id (Subtype.val : ↥T → X)).rank := by
      rw [← Matrix.rank_transpose ((bitMatrix g).submatrix id (Subtype.val : ↥T → X))]
      change _ = (bitMatrix (strip (Function.swap g) T)).rank
      rw [hs]
    rw [ht]
    exact ha
  nlinarith only [hx,hy,Nat.mul_le_mul_left (4*budget H) he]

end LogRank.Unified
