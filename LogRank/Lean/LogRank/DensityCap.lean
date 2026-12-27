module

public import LogRank.GuardGrowth

/-!
The threshold in the weighted test is well within the earlier
rank-retention budget. Every rectangle of appreciable probability
therefore has almost the full ordinary real rank.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Unified

open Dilute LogRank.Positive Exceptional Sparse Finset
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {s H : ℕ}

theorem degree_small (hs : 4 ≤ s) (hh : height s ≤ H) :
    Positive.degree H s ≤ 4*H^2 := by
  have he := double_height (show 3 ≤ s by omega)
  rw [max_eq_right hs] at he
  exact (Nat.mul_le_mul_left H (he.trans (Nat.mul_le_mul_left 4 hh))).trans_eq
    (by ring)

theorem cap_small (hs : 4 ≤ s) (hh : height s ≤ H) : cap H H s ≤ 2^(32*H^3) := by
  have hp := (height_pos _).trans_le hh
  have h₀ : s ≤ 2^H := (lt_two_height _).le.trans (Nat.pow_le_pow_right (by decide) hh)
  have h₁ : positions H H ≤ 2^(5*H) := (positions_le _ _).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have h₂ : 1+2^H*(H+1) ≤ 2^(3*H) := by
    have ht := Nat.mul_le_mul_left (2^H) (show H+1 ≤ 2^H from Nat.lt_two_pow_self)
    rw [← pow_add] at ht
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show H+H+1 ≤ 3*H by omega))
    rw [pow_succ]
    have := Nat.two_pow_pos (H+H)
    omega
  have h₃ := (Nat.pow_le_pow_left h₁ (Positive.degree H s)).trans
    (Nat.pow_le_pow_right (Nat.two_pow_pos _) (degree_small hs hh))
  have h₄ : H ≤ H^3 := by simpa using Nat.pow_le_pow_right hp (by decide : 1 ≤ 3)
  apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (by decide : 32 ≤ 2^5) h₀) h₃) (Nat.pow_le_pow_left h₂ 2)).trans
  rw [← pow_add,← pow_mul,← pow_add,← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [show 5*H*(4*H^2) = 20*H^3 by ring]
  omega

theorem Guard.no_edge [Nonempty X] {g : X → X → Bool} (h : Guard g H)
    (he : Function.swap g = g) : ¬ Edge g H H (cap H H (bitMatrix g).rank) := by
  intro hh
  have hr := h.large
  have hc : (H+3+H)*Positive.degree H (bitMatrix g).rank+6 ≤ price H := by
    have hd := degree_small (by omega) h.height
    have hp := h.pos
    have hx := (Nat.mul_le_mul (show H+3+H ≤ 5*H by omega) hd).trans_eq
      (show 5*H*(4*H^2)=20*H^3 by ring)
    have hy := Nat.pow_le_pow_right hp (by decide : 3 ≤ 6)
    have := pow_pos hp 6
    unfold price
    omega
  have ht := hh.drop h.pos (by omega) le_rfl
  rw [he,or_self] at ht
  obtain ⟨U,hu,hU⟩ := ht
  apply h.big U (by rw [Nat.mul_comm]; exact hu) (by decide : 0 < 2)
    (by have hh := h.pos; unfold budget; have := pow_pos hh 2; omega) hc
  exact hU.trans ((le_retain (by decide : 0 < 2*2)).mpr (by omega))

end LogRank.Unified
