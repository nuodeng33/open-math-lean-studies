module

public import LogRank.CanopyEasyRound

/-! Real losses and an exponential area guarantee, measured relative to the selected subtable. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.CanopyEasy

open Finset Real Matrix Compression Moment LogRankConjecture
open scoped Classical
variable {H X Y : Type} [Fintype H] [Fintype X] [Fintype Y]
    {f : X → Y → Bool} {U V : Finset X} {T W : Finset Y}
    {x : X → H → ℝ} {y : Y → H → ℝ} {r n u : ℕ} {c L : ℝ}

def rowLoss (c L : ℝ) := 2^52*L^4*(c⁻¹)^2
def colLoss (L : ℝ) := 2^10*L

theorem rectangle_real (h : Canopy.Fit f U T c x y) (hf : (commMatrix f).rank ≤ r)
    (hl : 16 ≤ L) (hr : log ((r:ℝ)+1) ≤ L) :
    ∃ V ⊆ U, ∃ W ⊆ T, ∃ b : Bool, V.Nonempty ∧ W.Nonempty ∧
      log ((U.card:ℝ) / V.card) ≤ rowLoss c L ∧
      log ((T.card:ℝ) / W.card) ≤ colLoss L ∧
      ∀ i ∈ V, ∀ j ∈ W, f i j = b := by
  obtain ⟨n,hn,hsize,hmax⟩ := round_rank hl hr
  obtain ⟨u,hu,hprice⟩ := round_cost h.pos h.one
  obtain ⟨V,hVU,W,hWT,b,hV,hW,hv,hw,hb⟩ := rectangle h hf hn hsize hu
  exact ⟨V,hVU,W,hWT,b,hV,hW,
    (log_bound h.row hV hv).trans (row_cost hmax hprice),
    (log_bound h.col hW hw).trans (col_cost hmax),hb⟩

omit [Fintype X] in
theorem size_lower (hu : U.Nonempty) (hv : V.Nonempty)
    (h : log ((U.card:ℝ)/V.card) ≤ L) :
    (U.card:ℝ) * exp (-L) ≤ V.card := by
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos L),mul_comm]
  exact (div_le_iff₀ (card_real hv)).mp
    ((Real.log_le_iff_le_exp (div_pos (card_real hu) (card_real hv))).mp h)

theorem area_real (h : Canopy.Fit f U T c x y) (hf : (commMatrix f).rank ≤ r)
    (hl : 16 ≤ L) (hr : log ((r:ℝ)+1) ≤ L) :
    ∃ V ⊆ U, ∃ W ⊆ T, ∃ b : Bool, V.Nonempty ∧ W.Nonempty ∧
      (U.card:ℝ) * T.card * exp (-(rowLoss c L + colLoss L)) ≤ (V.card:ℝ) * W.card ∧
      ∀ i ∈ V, ∀ j ∈ W, f i j = b := by
  obtain ⟨V,hVU,W,hWT,b,hV,hW,hv,hw,hb⟩ := rectangle_real h hf hl hr
  refine ⟨V,hVU,W,hWT,b,hV,hW,?_,hb⟩
  rw [neg_add,exp_add,mul_mul_mul_comm]
  exact mul_le_mul (size_lower h.row hV hv) (size_lower h.col hW hw)
    (by positivity) (Nat.cast_nonneg _)

end LogRank.CanopyEasy
