module

public import RankCompetition.NR01.TransferThree
public import RankCompetition.NR01.TransferRestricted

/-! Necessary rank and incidence conditions on every choice of
visible representatives in the smaller slice. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module
open scoped Classical

namespace RankCompetition.NR01.Transfer.SpanCuts
open RankCompetition.NR01.Odd Odd.Slice

variable {n r : ℕ}

def allowance (r : ℕ) := 4 - r%2

lemma density_arithmetic (hn : 3 ≤ n) (hr : r < prediction n)
    {d : ℕ} (hd : 2 * d ≤ r + 3) : allowance r * 2^d < 8*n := by
  by_contra! he
  have hh := Nat.pow_le_pow_left he 2
  rw [mul_pow,mul_pow,← pow_mul,mul_comm d 2,allowance] at hh
  apply hr.not_ge
  apply prediction_of_capacity hn
  rcases Nat.mod_two_eq_zero_or_one r with h|h
  · have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2*d ≤ r+2 by omega)
    rw [pow_add] at h₁
    rw [h] at hh ⊢
    omega
  have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  rw [pow_add] at h₁
  rw [h] at hh ⊢
  omega

variable [NeZero n] {p : Pair n r} {e : Fin n → LiftVertices p}

structure DenseSubset (F : Fin n → Fin r → ℝ) (W : Finset (Fin n)) : Prop where
  three : 3 ≤ dim F W
  four : 4 ≤ W.card
  lower : allowance r * 2^(dim F W) < 8 * W.card
  upper : 8 * (W.card-1) ≤ allowance r * 2^(dim F W)
  half : ∀ U ⊆ W, dim F U < dim F W →
    2 * U.card < W.card ∨ U.card = 2 ∧ W.card = 4
  labels_count : 2 * (dim F W-1) ≤ (labels F W).card
  strict : W.card ≠ 4 → 2 * (dim F W-1) < (labels F W).card

theorem density (hn : 3 ≤ n) (hr : r < prediction n)
    (hs : 2 * finrank ℝ p.space ≤ r + 3)
    (h : Visible p e) : ∃ W, DenseSubset (fun j => (e j).val) W := by
  let F := fun j => (e j).val
  have h₃ := three_visible hn h
  have hd : dim F univ ≤ finrank ℝ p.space := Submodule.finrank_mono (subset_space e univ hn)
  have ha : Abundant F (allowance r) univ := by
    have he : 3 ≤ dim F univ := h₃ univ (by rw [card_univ,Fintype.card_fin];exact hn)
    have hn' : 4 ≤ n := by
      by_contra! hl
      have hc : prediction n ≤ 3 := prediction_of_capacity hn (r := 3) (by
        rw [show n = 3 by omega]
        decide)
      omega
    unfold Abundant
    rw [card_univ,Fintype.card_fin]
    exact ⟨hn',density_arithmetic hn hr (by omega)⟩
  obtain ⟨W,_,hw⟩ := ha.minimize
  have hm : 3 ≤ allowance r := by unfold allowance; omega
  have hc (x) (_ : x ∈ W) := rank_coordinates e W hn x
  exact ⟨W,h₃ W (by have := hw.1.1;omega),hw.1.1,hw.1.2,hw.size h₃ hm,
    fun _ hu => hw.half h₃ hm hu,hw.count h₃ hm hc,fun hz => hw.strict h₃ hm hz hc⟩

theorem density_lower (hn : 3 ≤ n)
    (hs : 2 * finrank ℝ p.space ≤ r + 3)
    (h : Visible p e)
    (hb : ∀ W : Finset (Fin n), ¬DenseSubset (fun j => (e j).val) W) : prediction n ≤ r := by
  by_contra! hr
  obtain ⟨W,hw⟩ := density hn hr hs h
  exact hb _ hw

end RankCompetition.NR01.Transfer.SpanCuts
