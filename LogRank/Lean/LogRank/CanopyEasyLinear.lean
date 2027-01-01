module

public import LogRank.CanopyEasyStrong

/-! A real area bound linear in both inverse amplitude and the logarithm of ordinary rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.CanopyEasy

open Finset Real Matrix Compression Moment LogRankConjecture
open scoped Classical
variable {H X Y : Type} [Fintype H] [Fintype X] [Fintype Y]
    {f : X → Y → Bool} {U V : Finset X} {T W : Finset Y}
    {x : X → H → ℝ} {y : Y → H → ℝ} {r n u : ℕ} {c L : ℝ}

variable {a b : ℕ} {M G : ℝ}

def areaLoss (c L : ℝ) := 2^11 * L * c⁻¹

theorem margin_loss {b : ℕ} (hc : 0 < c) (h₁ : c ≤ 1)
    (hl : 16 ≤ L) (hr : log ((r:ℝ)+1) ≤ L)
    (hb : (b:ℝ) ≤ 2*c⁻¹) :
    ((SignTest.exponent b (4*(r+1))+2:ℕ):ℝ) ≤ areaLoss c L := by
  obtain ⟨n,_,hn,hn'⟩ := round_rank hl hr
  have h₀ := (one_le_inv₀ hc).mpr h₁
  have ht : (height (4*(r+1)):ℝ)+1 ≤ 4*L := by
    have he : (height (4*(r+1)):ℝ) ≤ ((n+4:ℕ):ℝ) := Nat.cast_le.mpr (height_rank hn)
    rw [Nat.cast_add,Nat.cast_ofNat] at he
    linarith only [hn',he,hl]
  have h2 := mul_le_mul hb ht (by positivity) (by positivity)
  have h3 := le_mul_of_one_le_right (by linarith only [hl] : 0 ≤ L) h₀
  rw [SignTest.exponent,areaLoss]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  linarith only [h2,h3,hl]

theorem area_linear (h : Canopy.Fit f U T c x y) (hf : (commMatrix f).rank ≤ r)
    (hl : 16 ≤ L) (hr : log ((r:ℝ)+1) ≤ L) :
    ∃ V ⊆ U, ∃ W ⊆ T, ∃ b : Bool, V.Nonempty ∧ W.Nonempty ∧
      (U.card:ℝ)*T.card*exp (-(areaLoss c L)) ≤ (V.card:ℝ)*W.card ∧
      ∀ i ∈ V, ∀ j ∈ W, f i j = b := by
  have hp := h.pos
  have hb : ((⌈c⁻¹⌉₊:ℕ):ℝ) ≤ 2*c⁻¹ := (Nat.ceil_lt_add_one (by positivity)).le.trans
    (by linarith only [(one_le_inv₀ h.pos).mpr h.one])
  obtain ⟨V,hv,W,hw,w,hV,hW,hs,he⟩ := rectangle_margin h hf (Nat.le_ceil c⁻¹)
  have hA : (U ×ˢ T).Nonempty := h.row.product h.col
  have hB : (V ×ˢ W).Nonempty := hV.product hW
  have hc := log_bound (s := SignTest.exponent ⌈c⁻¹⌉₊ (4*(r+1))+2) hA hB
    (by rwa [card_product,card_product])
  have hsize := size_lower hA hB (hc.trans (margin_loss hp h.one hl hr hb))
  rw [card_product,card_product,Nat.cast_mul,Nat.cast_mul] at hsize
  exact ⟨V,hv,W,hw,w,hV,hW,hsize,he⟩

end LogRank.CanopyEasy
