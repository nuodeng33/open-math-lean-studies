module

public import LogRank.EquinoxLocal
public import LogRank.Grove

/-! The same selected row and column lists keep a prescribed reserve of communication hardness. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Equinox

open Finset Real
open scoped Classical
open Matrix Angle Compression LogRankConjecture Volume Subtable
variable {X Y H Z J : Type} {f : X → Y → Bool}
  {U V : Finset X} {T W : Finset Y} {L A B c : ℝ} {r n k : ℕ}


variable [Fintype X] [Fintype Y] {a b t m : ℕ}

theorem large_sides (hu : U.Nonempty) (ht : T.Nonempty)
    (hh : Fintype.card X * Fintype.card Y ≤ 2^b * (U.card*T.card)) :
    Fintype.card X ≤ 2^b * U.card ∧ Fintype.card Y ≤ 2^b * T.card := by
  constructor
  · apply le_of_mul_le_mul_right _ (card_pos.mpr ht)
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ (card_le_univ _)).trans hh
  apply le_of_mul_le_mul_left _ (card_pos.mpr hu)
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_right _ (card_le_univ _)).trans hh

theorem selected_sides (h : Peak f L U T) (hf : (commMatrix f).rank ≤ r)
    (ha : L * height r ≤ a) :
    Fintype.card X ≤ 2^a * U.card ∧ Fintype.card Y ≤ 2^a * T.card := by
  have hs : Canopy.loss U T ≤ L*log ((r:ℝ)+1)/2 := by
    have hl := Real.log_nonneg (norm_ge f h.row h.col)
    linarith only [h.loss hf,mul_nonneg h.pos.le hl]
  exact large_sides h.row h.col
    (CanopyEasy.area_count h.row h.col hs h.pos (Grove.height_log _) ha)

theorem Resistant.pull (h : Resistant f (a+b) m)
    (hu : Fintype.card X ≤ 2^a * U.card) (ht : Fintype.card Y ≤ 2^a * T.card) :
    Resistant (cut f U T) b m := by
  intro V W hv hw
  rw [Fintype.card_coe] at hv hw
  have hs := h (ambient V) (ambient W)
    (by simpa only [pow_add,mul_assoc,stable_ambient_card] using
      hu.trans (Nat.mul_le_mul_left (2^a) hv))
    (by simpa only [pow_add,mul_assoc,stable_ambient_card] using
      ht.trans (Nat.mul_le_mul_left (2^a) hw))
  have hx (i : ↥(ambient V)) : ∃ v : ↥V, v.val.val = i.val := by
    obtain ⟨w,hv',he⟩ := mem_ambient.mp i.property
    exact ⟨⟨w,hv'⟩,he⟩
  have hy (j : ↥(ambient W)) : ∃ w : ↥W, w.val.val = j.val := by
    obtain ⟨z,hw',he⟩ := mem_ambient.mp j.property
    exact ⟨⟨z,hw'⟩,he⟩
  choose l hl using hx
  choose p hp using hy
  have he := (computes_min (cut (cut f U T) V W)).pullInputs l p
  simp only [cut,hl,hp] at he
  exact hs.trans_le he.cost_le

end LogRank.Equinox
