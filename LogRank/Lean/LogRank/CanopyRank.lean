module

public import LogRank.CanopyPeak
public import LogRank.CanopyCompact

/-! An unconditional dimension and log-area guarantee for the jointly selected subtable. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Canopy

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {H J X Y Z : Type} [Fintype H] [Fintype J] [Fintype Z]
    {U V : Finset X} {T W : Finset Y} {K : ℕ} {c R δ L : ℝ}


open LogRankConjecture
variable {f : X → Y → Bool} {x : X → H → ℝ} {y : Y → H → ℝ}

variable [Fintype X] [Fintype Y] {r : ℕ}

def loss (U : Finset X) (T : Finset Y) :=
  log ((Fintype.card X:ℝ) / U.card) + log ((Fintype.card Y:ℝ) / T.card)

theorem advance (h : Fit f U T c x y) (hl : 0 < L)
    (hs : score L (√((r:ℝ)+1))⁻¹ (univ : Finset X) (univ : Finset Y) ≤ score L c U T) :
    (√((r:ℝ)+1))⁻¹ ≤ c ∧ loss U T ≤ L * log ((r:ℝ)+1) / 2 := by
  have hx := card_real h.row
  have hy := card_real h.col
  have h₁ := (Nat.cast_le (α := ℝ)).mpr (card_le_univ U)
  have h₂ := (Nat.cast_le (α := ℝ)).mpr (card_le_univ T)
  unfold score at hs
  rw [card_univ,card_univ] at hs
  refine ⟨?_,?_⟩
  · apply (Real.log_le_log_iff (by positivity) h.pos).mp
    apply le_of_mul_le_mul_left _ hl
    linarith only [hs,log_le_log hx h₁,log_le_log hy h₂]
  rw [loss,Real.log_div (hx.trans_le h₁).ne' hx.ne',Real.log_div (hy.trans_le h₂).ne' hy.ne']
  rw [Real.log_inv,Real.log_sqrt (by positivity)] at hs
  linarith only [hs,mul_nonpos_of_nonneg_of_nonpos hl.le (log_nonpos h.pos.le h.one)]

theorem ranked [Nonempty X] [Nonempty Y] (hl : 0 < L)
    (hr : (commMatrix f).rank ≤ r) :
    ∃ (U : Finset X) (T : Finset Y) (d : ℕ) (c : ℝ) (x : X → Fin d → ℝ)
      (y : Y → Fin d → ℝ), Fit f U T c x y ∧ d ≤ r+1 ∧
      Stable f L c U T ∧ (√((r:ℝ)+1))⁻¹ ≤ c ∧ loss U T ≤ L * log ((r:ℝ)+1) / 2 := by
  obtain ⟨I,_,a,b,_,ha,hb,h⟩ := RankDesign.chart_tight f hr
  have h₀ : Fit f univ univ (√((r:ℝ)+1))⁻¹ a b := by
    refine ⟨univ_nonempty,univ_nonempty,by positivity,fun i _ => (ha i).le,
      fun j _ => (hb j).le,?_⟩
    intro i _ j _
    rw [h,div_eq_mul_inv,mul_comm]
  obtain ⟨H,_,U,T,c,x,y,hfit,he,hs⟩ := attain h₀ hl.le
  obtain ⟨d,u,v,hd,h'⟩ := hfit.compressed hr
  exact ⟨U,T,d,c,u,v,h',hd,he,advance h' hl hs⟩

end LogRank.Canopy
