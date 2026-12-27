module

public import LogRank.ExtendWeights

/-!
A supply consists of laws on arbitrary sufficiently large rectangles,
already viewed as arrays indexed by the entire table.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Coupling

open Unified LogRank.Positive Finset
variable {I X Y : Type} [Fintype X] [Fintype Y] [Fintype I]
    {f : X → Y → Bool} {g : I → I → Bool} {H B J : ℕ}

structure Packet (f : X → Y → Bool) (H J : ℕ) (A : Finset X) (D : Finset Y)
    (v : X → Y → ℝ) : Prop where
  pos : ∀ x y, 0 ≤ v x y
  one : mass v = 1
  bounded : ∀ x y, area X Y * v x y ≤ J
  left : ∀ x y, x ∉ A → v x y = 0
  right : ∀ x y, y ∉ D → v x y = 0
  test : Quiet f (2*H) v

def Supply (f : X → Y → Bool) (H B J : ℕ) : Prop :=
  ∀ (A : Finset X) (D : Finset Y), Fintype.card X ≤ B^2 * A.card → Fintype.card Y ≤ B^2 * D.card →
    ∃ v, Packet f H J A D v

def base (H : ℕ) := 2^(4*H)
def ceiling (H : ℕ) := 2^(512*H^3)

theorem cap_room {s : ℕ} (hs : 4 ≤ s) (hh : height s ≤ H) :
    (base H)^2*(base H)^2*cap (2*H) (2*H) s ≤ ceiling H := by
  have hp := (height_pos _).trans_le hh
  have ht := cap_small hs (hh.trans (show H ≤ 2*H by omega))
  apply (Nat.mul_le_mul_left _ ht).trans
  unfold base ceiling
  rw [← pow_mul,← pow_add,← pow_add,show 32*(2*H)^3=256*H^3 by ring]
  apply Nat.pow_le_pow_right (by decide)
  have he := Nat.pow_le_pow_right hp (by decide : 1 ≤ 3)
  rw [pow_one] at he
  omega

theorem supplies [Nonempty I] (h : Guard g H) (hs : Function.swap g = g) :
    Supply g H (base H) (ceiling H) := by
  intro A D ha hd
  have h₁ := ha
  have h₂ := hd
  unfold base at h₁ h₂
  rw [← pow_mul] at h₁ h₂
  obtain ⟨v,hp,hc,ht⟩ := missing_edge.mp (no_block h hs A D h₁ h₂ (by omega))
  obtain ⟨hu,hm,hv,hq⟩ := ht.normalize hc hp
  let w := (mass v)⁻¹ • v
  refine ⟨extend w,?_,(extend_mass w).trans hm,?_,extend_row w,extend_col w,
    extend_quiet g hq⟩
  · intro x y
    by_cases hx : x ∈ A
    · by_cases hy : y ∈ D
      · rw [extend_in w ⟨x,hx⟩ ⟨y,hy⟩]
        exact hu _ _
      rw [extend_col w _ _ hy]
    rw [extend_row w _ _ hx]
  intro x y
  by_cases hx : x ∈ A
  · by_cases hy : y ∈ D
    · let j : ↥A := ⟨x,hx⟩
      let l : ↥D := ⟨y,hy⟩
      rw [extend_in w j l]
      have hr := h.large
      have hg : area I I ≤ ((base H:ℝ)^2*(base H:ℝ)^2)*area ↥A ↥D := by
        unfold area
        rw [Fintype.card_coe,Fintype.card_coe,mul_mul_mul_comm]
        exact_mod_cast Nat.mul_le_mul ha hd
      have hw := hv j l
      rw [hm,mul_one] at hw
      apply (mul_le_mul_of_nonneg_right hg (hu j l)).trans
      rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_left hw (by positivity)).trans ?_
      exact_mod_cast cap_room (by omega) h.height
    rw [extend_col w _ _ hy,mul_zero]
    positivity
  rw [extend_row w _ _ hx,mul_zero]
  positivity

end LogRank.Coupling
