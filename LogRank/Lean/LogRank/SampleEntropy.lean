module

public import LogRank.SampleVariation

/-! An entropy minimizer and bounds on its restrictions, as in Luo §5.1. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Moment

open Finset Matrix Real
variable {I J Y : Type} [Fintype I] [Fintype J]
  {U V T : Finset Y} {K : ℝ} {w : Y → I → ℝ}

variable [DecidableEq I]

def cost (K : ℝ) (w : Y → I → ℝ) (U : Finset Y) :=
  entropy (spectrum w U).val - log (U.card : ℝ) / K

def Best (K : ℝ) (w : Y → I → ℝ) (U : Finset Y) : Prop :=
  ∀ V ⊆ U, V.Nonempty → cost K w U ≤ cost K w V

theorem best_exists [Nonempty I] (hK : 0 < K) (hT : T.Nonempty)
    (hw : ∀ y, w y ⬝ᵥ w y = 1) :
    ∃ U ⊆ T, U.Nonempty ∧ log ((T.card : ℝ) / U.card) ≤ K * log (Fintype.card I)
      ∧ Best K w U := by
  classical
  let P := T.powerset.filter (fun V => V.Nonempty)
  have ht : T ∈ P := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hT⟩
  obtain ⟨U,hu,h⟩ := exists_min_image P (cost K w) ⟨T,ht⟩
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hu
  have hs := mem_powerset.mp h₁
  refine ⟨U,hs,h₂,?_,fun V hv hn => h V
    (mem_filter.mpr ⟨mem_powerset.mpr (hv.trans hs),hn⟩)⟩
  have h₀ := entropy_nonneg (spectrum w U).nonneg ((spectrum w U).total h₂ hw)
  have h₃ := entropy_card (spectrum w T).nonneg ((spectrum w T).total hT hw)
  have h₄ := h T ht
  rw [cost,cost] at h₄
  rw [log_div (card_real hT).ne' (card_real h₂).ne',mul_comm,← div_le_iff₀ hK,sub_div]
  linarith only [h₀,h₃,h₄]

theorem Best.lower (h : Best K w U) (hu : U.Nonempty) (hs : V ⊆ U) (hv : V.Nonempty) :
    entropy (spectrum w U).val - log ((U.card : ℝ) / V.card) / K ≤
    entropy (spectrum w V).val := by
  have he := h V hs hv
  rw [cost,cost] at he
  rw [log_div (card_real hu).ne' (card_real hv).ne',sub_div]
  linarith only [he]

theorem log_loss {a b : ℝ} (hK : 0 < K) (hb : 0 < b) (ha : 0 < a+b) :
    b * (log ((a+b)/b) / K) ≤ a * (1/K) := by
  have h := log_le_sub_one_of_pos (div_pos ha hb)
  rw [← mul_div_assoc,← mul_div_assoc,mul_one]
  apply div_le_div_of_nonneg_right _ hK.le
  have he := mul_le_mul_of_nonneg_left h hb.le
  rw [mul_sub,mul_div_cancel₀ _ hb.ne',mul_one] at he
  linarith only [he]

theorem Best.score_bound (h : Best K w U) (hK : 0 < K)
    (hw : ∀ y, w y ⬝ᵥ w y = 1) (hu : U.Nonempty) (hs : V ⊆ U) (hv : V.Nonempty) :
    avg V (score (spectrum w U)) ≤ entropy (spectrum w U).val + 1/K := by
  classical
  let W := U \ V
  by_cases hn : W.Nonempty
  · let A := spectrum w U
    let B := spectrum w W
    have hi : W ⊆ U := sdiff_subset
    have hl := (h.lower hu hi hn).trans
      (sub_nonneg.mp ((gap_nonneg A B).trans (gap_bill A B hu hn hi hw)))
    have hc : (V.card:ℝ)+W.card = U.card := by
      rw [add_comm]
      exact_mod_cast card_sdiff_add_card_eq_card hs
    have he := log_loss (a := V.card) hK (card_real hn) (hc.symm ▸ card_real hu)
    rw [hc] at he
    have ht := mul_le_mul_of_nonneg_left hl (card_real hn).le
    rw [avg_times hn] at ht
    have ht' := avg_times hu (score A)
    rw [score_self] at ht'
    have hm : (∑ i ∈ W, score A i) + ∑ i ∈ V, score A i = ∑ i ∈ U, score A i :=
      sum_sdiff hs
    apply le_of_mul_le_mul_left _ (card_real hv)
    rw [avg_times hv]
    change (∑ i ∈ V, score A i) ≤ (V.card : ℝ) * (entropy A.val + 1/K)
    change (W.card : ℝ) * (entropy A.val - log ((U.card:ℝ)/W.card) / K) ≤
      ∑ i ∈ W, score A i at ht
    linarith only [he,ht,ht',hm,congrArg (· * entropy A.val) hc]
  have he : U ⊆ V := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hn)
  rw [Subset.antisymm hs he,score_self]
  exact le_add_of_nonneg_right (by positivity)

end LogRank.Moment
