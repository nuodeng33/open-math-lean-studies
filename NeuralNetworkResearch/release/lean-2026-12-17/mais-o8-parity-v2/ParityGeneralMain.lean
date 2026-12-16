import ParityGeneralForced
import ParityGeneralTop
import ParityGeneralAssembly
/-! # Appendix A for all published widths, weights, step sizes, and probability laws -/
noncomputable section
namespace MAIS.CoinLine.ParityGeneral
open Mixed Finset Filter Real Set
open scoped Topology
open Parity (State a u sep dominated_increment convergence_of_increment sign_persistence)

variable {L : ℕ} {ε : ℝ}

open MeasureTheory

theorem no_bad_ties (hp : Epsilon ε) (hL : 8 ≤ L) {η : ℝ} (he : 0 < η) {Y : ℕ → State}
    (hy : motion L ε η Y) {U : Hidden} {l : ℝ} (hs : widthShape L U l)
    (hb : 0 < U.2.1) (hlm : -1/2 < l) (hlm' : l < 0) (ha : ∀ n, 0 < a (Y n))
    (hz : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U))
    (hbal : balanced L ε U) (hq : 0 < maskField L ε (live L U) (probe L)) :
    ∀ᶠ n in atTop, ∀ i ∈ negTies L U, i ∉ live L (u (Y n)) := by
  have ht (i : Datum L) : ∀ᶠ n in atTop, i ∈ negTies L U → i ∉ live L (u (Y n)) := by
    by_cases hi : i ∈ negTies L U
    swap
    · exact Eventually.of_forall fun _ h => (hi h).elim
    have hF := eventual_sign_family hz hu (fun F hF => forced_negative_ties hp hL hlm hlm' hs hb hbal hq hi hF)
    obtain ⟨k,hk⟩ := eventually_atTop.mp hF
    have hslope (n : ℕ) (hk' : k ≤ n) : g (u (Y n)) i ≤ g (u (Y (n+1))) i := by
      unfold g
      rw [hy n,step_gate]
      exact le_add_of_nonneg_right (mul_nonneg (mul_pos he (ha n)).le (hk n hk').le)
    have hh (n : ℕ) (hn : k ≤ n) (m : ℕ) (hm : n ≤ m) : g (u (Y n)) i ≤ g (u (Y m)) i := by
      induction m,hm using Nat.le_induction with
      | base => rfl
      | succ m hm ih => exact ih.trans (hslope m (hn.trans hm))
    filter_upwards [eventually_ge_atTop k] with n hn _
    rw [mem_live,not_lt]
    have h := ge_of_tendsto (g_limit hu i) (eventually_atTop.mpr ⟨n,hh n hn⟩)
    rw [(mem_filter.mp hi).2.2] at h
    exact h
  exact eventually_all.mpr ht

theorem probe_of_good_mask (hp : Epsilon ε) {U : Hidden} {F : Finset (Datum L)}
    (hF : later L U F) (hn : ∀ i ∈ negTies L U, i ∉ F) :
    maskField L ε (live L U) (probe L) ≤ maskField L ε F (probe L) := by
  unfold maskField
  apply sum_le_sum_of_subset_of_nonneg hF.1
  intro i hi hni
  have h : p i < c i := by
    by_contra! ht
    exact hn i (mem_filter.mpr ⟨mem_univ _,
      lt_of_le_of_ne ht (encoded i).2.2.2.1.symm,hF.2 i hi hni⟩) hi
  rw [label,if_pos h,mul_one]
  exact mul_nonneg (by have := weight_pos hp.1 hp.2 i;positivity) (probe_pair_positive i)

theorem completes (hp : Epsilon ε) (hL : 8 ≤ L) (hW : 2*(L:ℝ) ≤ largeWeight L ε) :
    Completes L ε := by
  intro η he Y hy U l hs hb hlm ha hLive hz hu hbal hJ hq
  have hp' : 0 < U.2.1 := by
    rcases lt_or_gt_of_ne hb with h|h
    · exact (lt_asymm hq (negative_price_slope hp hL hs h hbal hJ)).elim
    · exact h
  have hl' := rising_lambda_negative hp hL hW hs hp' hbal
  have hn := no_bad_ties hp hL he hy hs hp' hlm hl' ha hz hu hbal hq
  have hf (F : Finset (Datum L)) :
      ∀ᶠ n in atTop, later L U F → (∀ i ∈ negTies L U, i ∉ F) → live L (u (Y n)) = F →
        0 < vectorField L ε (Y n) (probe L) := by
    by_cases hF : later L U F ∧ ∀ i ∈ negTies L U, i ∉ F
    swap
    · exact Eventually.of_forall fun _ h₁ h₂ _ => (hF ⟨h₁,h₂⟩).elim
    have hf' : 0 < maskField L ε F (probe L) := hq.trans_le (probe_of_good_mask hp hF.1 hF.2)
    filter_upwards [(convergence_on_mask (F:=F) hz hu (probe L)).eventually (lt_mem_nhds hf')]
      with n h _ _ heq
    simpa only [vectorField,heq] using h
  apply one_way he hy ha
  left
  filter_upwards [eventually_all.mpr hf,hn,later_eventually (L:=L) hu] with n hn' hn h
  exact (hn' _ h hn rfl).le

theorem claim (hL : 8 ≤ L) (hpos : 0 < ε) (hε : ε ≤ 1)
    (hW : 2*(L:ℝ) ≤ largeWeight L ε) {η : ℝ} (hη : 0 < η) (hs : η ≤ stepsize L)
    {S : State} (hS : S ∈ strictEvent L ε η) :
    (∀ᶠ n in atTop, 0 < f (evolve L ε η S n) (probe L)) ∨
    (∀ᶠ n in atTop, ¬0 < f (evolve L ε η S n) (probe L)) :=
  strict_fixed ⟨hpos,hε⟩ hL (completes ⟨hpos,hε⟩ hL hW)
    (fun hsh hneg hb => lambda_neg_price ⟨hpos,hε⟩ hL hsh hneg hb) hη hs hS

theorem equation_A2 (hL : 8 ≤ L) (hpos : 0 < ε) (hε : ε ≤ 1)
    (hW : 2*(L:ℝ) ≤ largeWeight L ε) {η : ℝ} (hη : 0 < η) (hs : η ≤ stepsize L)
    (μ : Measure State) [IsFiniteMeasure μ] :
    Tendsto (fun n => μ.real (strictEvent L ε η ∩ hit L ε η n)) atTop
      (𝓝 (μ.real (strictEvent L ε η ∩ lastingHit L ε η))) :=
  appendix_A2 ⟨hpos,hε⟩ hL (completes ⟨hpos,hε⟩ hL hW)
    (fun hsh hneg hb => lambda_neg_price ⟨hpos,hε⟩ hL hsh hneg hb) hη hs μ

theorem both_parities (hL : 8 ≤ L) (hpos : 0 < ε) (hε : ε ≤ 1)
    (hW : 2*(L:ℝ) ≤ largeWeight L ε) {η : ℝ} (hη : 0 < η) (hs : η ≤ stepsize L)
    (μ : Measure State) [IsFiniteMeasure μ] (δ : ℕ) :
    Tendsto (fun n => μ.real (strictEvent L ε η ∩ hit L ε η (2*n+δ))) atTop
      (𝓝 (μ.real (strictEvent L ε η ∩ lastingHit L ε η))) := by
  have ht : Tendsto (fun n : ℕ => 2*n + δ) atTop atTop :=
    tendsto_atTop.2 fun b => eventually_atTop.2 ⟨b,fun n hn => by omega⟩
  exact (equation_A2 hL hpos hε hW hη hs μ).comp ht

theorem large_weight_eventually {Ls : ℕ → ℕ} {es : ℕ → ℝ}
    (h : Tendsto es atTop (𝓝 (1/5))) :
    ∀ᶠ n in atTop, 2*(Ls n:ℝ) ≤ largeWeight (Ls n) (es n) := by
  filter_upwards [h.eventually (lt_mem_nhds (show 0 < (1:ℝ)/5 by norm_num)),
    h.eventually (gt_mem_nhds (show (1:ℝ)/5 < 1/3 by norm_num))] with n hn hn'
  have hs : (2:ℝ) ≤ (1-es n)/(es n) := (le_div_iff₀ hn).mpr (by linarith only [hn'])
  unfold largeWeight
  rw [mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) (Ls n))]

#print axioms claim
#print axioms equation_A2
#print axioms both_parities


end MAIS.CoinLine.ParityGeneral
