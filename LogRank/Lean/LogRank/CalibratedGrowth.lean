module

public import LogRank.SeedMass

/-! A Plünnecke iteration absorbs the whole dimension of a seed.
No choice of a low-leverage basis or positive scaling is required. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Correlation

open Finset ProductGrowth
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {b : Bool} {d n B : ℕ} {e : ℝ} {S : Space X}

theorem Calibrated.obstruct (h : Calibrated f b (256*B) (d*n*2) e)
    (hb : 0 < B) (hd : 0 < d) (hn : 0 < n) (hs : 0 < dim S)
    (hm : dim ((1 ⊔ columns f)^d * S) ≤ B^(d*2)*dim S) :
    ∃ (u : X → ℝ), u ∈ S ∧ u ≠ 0 ∧
      (supp u).card * 2^(d*n*2) ≤ dim S * Fintype.card X := by
  obtain ⟨U,hu,hp,hg⟩ := small_growth _ _ hs hm
  obtain ⟨u,hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hp
  refine ⟨u.val,hu u.property,fun he => hx (Subtype.ext he),?_⟩
  have hh := h.mass hb (Nat.mul_pos hd hn) u.property
  have hm' := hg n
  rw [← pow_mul,← pow_mul,Nat.mul_right_comm d 2 n] at hm'
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hb (d*n*2))
  apply le_trans _ ((Nat.mul_le_mul_right (Fintype.card X) hm').trans_eq
    (show B^(d*n*2)*dim S*Fintype.card X =
      dim S*Fintype.card X*B^(d*n*2) by ring))
  rw [mul_pow,← Nat.mul_assoc] at hh
  exact hh

/-- On this one table, all real function spaces with no sufficiently
small supports must have large product growth. -/
theorem Calibrated.grow (h : Calibrated f b (256*B) (d*n*2) e)
    (hb : 0 < B) (hd : 0 < d) (hn : 0 < n) (hs : 0 < dim S)
    (hu : ∀ u ∈ S, u ≠ (0 : X → ℝ) →
      dim S * Fintype.card X < (supp u).card * 2^(d*n*2)) :
    B^(d*2)*dim S < dim ((1 ⊔ columns f)^d * S) := by
  by_contra! hk
  obtain ⟨u,ha,hb',hc⟩ := h.obstruct hb hd hn hs hk
  exact (hu u ha hb').not_ge hc

end LogRank.Correlation
