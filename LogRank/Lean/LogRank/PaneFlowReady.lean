module

public import LogRank.PaneFlowNormal

/-! Push the selected witnesses to the two smaller input spaces. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PaneFlow

open Finset Real Matrix Jet Moment
open scoped Classical

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]


namespace Band
variable [DecidableEq H] [DecidableEq L] {K e : ℕ} {x : Y → H → ℝ} {y : Y → L → ℝ}
    {U V : Finset Y} (A : Spectrum x U) (B : Spectrum y U) (j r : ℕ)
    {z : Y → Z → ℝ} {Q : Matrix Z (H × L) ℝ}

theorem response (Q : Matrix Z (H × L) ℝ) (z : Y → Z → ℝ) (i : Y) :
    z i ⬝ᵥ (both A B (slice A j) (slice B r) Q *ᵥ
      tens (normalized A j i) (normalized B r i)) =
      gain (weight A j) * gain (weight B r) * score A B z Q j r i := by
  rw [both_apply,normalized,normalized,mulVec_smul,mulVec_smul]
  exact value_scale Q (z i) (part A (slice A j) (x i)) (part B (slice B r) (y i)) _ _

theorem prepared (h : Selected K U x y z Q) (hK : 2^256 ≤ K)
    (hl : Fintype.card H ≤ K^e) (hr : Fintype.card L ≤ K^e)
    (ho : Fintype.card Z ≤ K^e) (hu : V ⊆ U) (hn : V.Nonempty)
    (hc : (U.card:ℝ) ≤ V.card * (K:ℝ)^1202)
    (hf : ∀ i ∈ V, 64/(K:ℝ)^1202 ≤ score A B z Q j r i ∧
        Fits A K j i ∧ Fits B K r i) :
    Nonempty (↥(slice A j)) ∧ Nonempty (↥(slice B r)) ∧
    Ready K e V (normalized A j) (normalized B r) z
      (both A B (slice A j) (slice B r) Q)
      (rate K (weight A j) (weight B r)) := by
  obtain ⟨i,hi⟩ := hn
  obtain ⟨hs,hx,hy⟩ := hf i hi
  have ha := two_bounds A B h j r i (hu hi)
  have hk := big hK
  have hp := pos hk
  have hp₀ := positive_weight hk hs (ha.1.trans hx)
  have hq₀ := positive_weight hk hs (ha.2.trans hy)
  have hp' : 0 < weight A j := lt_of_lt_of_le (by positivity) hp₀
  have hq' : 0 < weight B r := lt_of_lt_of_le (by positivity) hq₀
  have hp₁ := weight_le A h.nonempty h.xunit j
  have hq₁ := weight_le B h.nonempty h.yunit r
  refine ⟨inhabited A j hp',inhabited B r hq',⟨⟨i,hi⟩,?_,?_,ho,both_short A B _ _ Q h.short,
    fun a h' => unit A j hK hp₀ (hf a h').2.1,
    fun a h' => unit B r hK hq₀ (hf a h').2.2,
    fun a h' => h.zunit a (hu h'),rate_lower hp hp' hq' hp₁ hq₁,?_,?_,
    fixed A j hK hp₀ h.left hu hc,fixed B r hK hq₀ h.right hu hc⟩⟩
  · rw [Fintype.card_coe]
    exact (card_le_univ _).trans hl
  · rw [Fintype.card_coe]
    exact (card_le_univ _).trans hr
  · intro a h'
    rw [response]
    exact rate_signal hp' hq' (hf a h').1
  exact rate_mass hp hp' hq' hq₁ (by positivity) (both_bound A B _ Q h.mean j)

end Band

end LogRank.PaneFlow
