module

public import LogRank.RootTableExtremal

/-! Every near optimum has a column count controlled by the original ordinary rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RootTable

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairLaw RootSelect Real
variable {t c s ε δ l : ℝ}

variable [Fintype X] [Fintype Y] [Fintype I]
  {z : Matrix Y I ℝ} {S T : Finset Y} {f : X → Y → Bool} {u : ℕ}

variable [Nonempty X] [Nonempty Y]

omit [Fintype I] in
theorem origin (f : X → Y → Bool) (u : ℕ) (ht : 0 ≤ t)
    (hr : (commMatrix f).rank ≤ r) :
    log (Fintype.card Y) - t * (1+2*(height r:ℝ)) ≤ high f u t := by
  obtain ⟨v,hv,hs⟩ := initial hr u
  have hcard : Fintype.card (Fin (Paths.signed f).rank) ≤ r+1 := by
    rw [Fintype.card_fin]
    exact (Paths.signed_rank f).trans (Nat.add_le_add_right hr _)
  have hvalue := RootSelect.ceiling (z := v) univ_nonempty (fun y _ => hs y)
  have h₀ : value v univ ≤ 2*((r:ℝ)+1)^2 := by
    have hb : (Fintype.card (Fin (Paths.signed f).rank):ℝ) ≤ r+1 := by exact_mod_cast hcard
    nlinarith only [hb,hvalue,Nat.cast_nonneg (α := ℝ) r]
  have hc : log ((r:ℝ)+1) ≤ height r := by
    simpa using StatePick.log_scale (Nat.succ_pos r) (by decide : 0 < 1)
      (show r+1 ≤ 2^height r * 1 by simpa using lt_two_height r)
  have hh := Real.log_le_log (zero_lt_one.trans_le (hv.low univ_nonempty)) h₀
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hh
  have he : log (value v univ) ≤ 1+2*(height r:ℝ) := by
    norm_num at hh
    linarith only [hh,hc,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  apply le_trans _ (highest hv univ_nonempty ht)
  rw [score,card_univ]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left he ht) _

def fee (q r : ℕ) := 2*(q*(2+2*height r))+1

theorem Candidate.thick (h : Candidate f u q z T)
    (hr : (commMatrix f).rank ≤ r) (hu : fee q r ≤ m) :
    2*Fintype.card Y ≤ 2^m*T.card := by
  have hi := origin f u (Nat.cast_nonneg q) hr
  have hq := h.close
  have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (by norm_num : (0:ℝ) < 2)) (Nat.cast_nonneg (α := ℝ) q)
  have hv := mul_nonneg (Nat.cast_nonneg (α := ℝ) q)
    (Real.log_nonneg (h.valid.low h.inhabited))
  rw [score] at hq
  have hh : log ((Fintype.card Y:ℝ)/T.card) ≤ ((q*(2+2*height r):ℕ):ℝ) := by
    rw [Real.log_div (by positivity) (StatePick.card_pos h.inhabited).ne']
    push_cast
    linarith only [hi,hq,hl,hv]
  have h' := StatePick.from_log Fintype.card_pos h.inhabited.card_pos hh
  apply (Nat.mul_le_mul_left 2 h').trans
  rw [← Nat.mul_assoc,← pow_succ']
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hu)

end LogRank.RootTable
