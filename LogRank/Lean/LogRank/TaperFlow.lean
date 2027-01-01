module

public import LogRank.TaperFlowPrice

/-! Keep a large coefficient while paying for one fixed projection. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.TaperFlow

open Finset Matrix Moment Real PaneFlow
open scoped Classical

variable {Y : Type} {K : ℕ} {U V : Finset Y}

set_option exponentiation.threshold 70000

private theorem keep_cost {k : ℝ} {W : Finset Y} {u : ℝ}
    (hk : 4 ≤ k) (hv : V.Nonempty) (hu : 1 / k^12000 < u)
    (h : (V.card:ℝ) * u ≤ (V.card:ℝ) * (u/2) + W.card + (V.card:ℝ) / (4 * k^12000)) :
    W.Nonempty ∧ log ((V.card:ℝ)/W.card) ≤ k^13000 := by
  have hp : 0 < k := by linarith
  have hl := mul_lt_mul_of_pos_left hu (card_real hv)
  rw [mul_one_div] at hl
  have hx : (V.card:ℝ) / (4 * k^12000) < W.card := by
    rw [mul_comm (4:ℝ),div_mul_eq_div_div] at h ⊢
    linarith only [h,hl]
  have hw : 0 < (W.card:ℝ) := lt_trans (div_pos (card_real hv) (by positivity)) hx
  have hn : W.Nonempty := card_pos.mp (by exact_mod_cast hw)
  have hc : (V.card:ℝ) / W.card ≤ 4 * k^12000 := by
    rw [div_le_iff₀ hw,mul_comm]
    exact (div_lt_iff₀ (by positivity)).mp hx |>.le
  have hr := log_le_sub_one_of_pos (div_pos (card_real hv) hw)
  exact ⟨hn,(hr.trans (sub_le_self _ zero_le_one)).trans (hc.trans (fee_bound hk))⟩

private theorem keep_event {f : Y → ℝ} {k : ℝ} (hk : 4 ≤ k)
    (hv : V.Nonempty) (hf : ∀ i ∈ V, f i ≤ 1) (hu : 1 / k^12000 < avg V f)
    (Bad : Y → Prop) (hb : (∑ i ∈ V, if Bad i then (1:ℝ) else 0) ≤
      (V.card:ℝ) / (4 * k^12000)) :
    ∃ W ⊆ V, W.Nonempty ∧ log ((V.card:ℝ)/W.card) ≤ k^13000 ∧
      ∀ i ∈ W, avg V f / 2 ≤ f i ∧ ¬ Bad i := by
  have h₀ : 0 < k := by linarith
  have hp : 0 < avg V f := lt_trans (by positivity) hu
  let Good := fun i => avg V f / 2 ≤ f i ∧ ¬ Bad i
  let W := V.filter Good
  have hh (i) (hi : i ∈ V) :
      f i ≤ avg V f / 2 + (if Good i then 1 else 0) + (if Bad i then 1 else 0) := by
    by_cases hs : Bad i
    · rw [ite_eq_left hs]
      split <;> linarith only [hp,hf i hi]
    rw [ite_eq_right hs,add_zero]
    by_cases hg : avg V f / 2 ≤ f i
    · rw [ite_eq_left (show Good i from ⟨hg,hs⟩)]
      linarith only [hp,hf i hi]
    · exact (le_of_not_ge hg).trans (le_add_of_nonneg_right (by split <;> norm_num))
  have ht := sum_le_sum hh
  rw [← avg_times hv,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
    ← sum_filter,sum_const,nsmul_eq_mul,mul_one] at ht
  have hw := keep_cost (W := W) hk hv hu (ht.trans (add_le_add le_rfl hb))
  exact ⟨W,filter_subset _ _,hw.1,hw.2,fun _ hi => (mem_filter.mp hi).2⟩

variable {H : Type} [Fintype H] {x : Y → H → ℝ} {P : Matrix H H ℝ} {f : Y → ℝ}

theorem push (hK : 10^10 ≤ K) (h : Tail K U x) (hs : V ⊆ U) (hv : V.Nonempty)
    (hl : log ((U.card:ℝ)/V.card) ≤ (K:ℝ)^50000)
    (hp : Contractive P) (hf : ∀ i ∈ V, f i ≤ 1)
    (hu : 1 / (K:ℝ)^12000 < avg V f)
    (hm : Angle.mass P / (Fintype.card H:ℝ) ≤ avg V f / (K:ℝ)^4) :
    ∃ W ⊆ V, W.Nonempty ∧ log ((V.card:ℝ)/W.card) ≤ (K:ℝ)^13000 ∧
      ∀ i ∈ W, avg V f / 2 ≤ f i ∧ test P (x i) ≤ 5 * avg V f / (K:ℝ)^4 := by
  let Bad := fun i => 4 * Angle.mass P / (Fintype.card H:ℝ) + 1 / (K:ℝ)^64000 < test P (x i)
  have ht : (∑ i ∈ V, if Bad i then (1:ℝ) else 0) ≤
      (V.card:ℝ) / (4 * (K:ℝ)^12000) := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by split <;> norm_num))
    exact (h P hp).trans (restricted_charge hK hs hv hl)
  obtain ⟨W,hw,hn,hc,hi⟩ := keep_event (k_four hK) hv hf hu Bad ht
  refine ⟨W,hw,hn,hc,?_⟩
  intro i hui
  refine ⟨(hi i hui).1,(le_of_not_gt (hi i hui).2).trans ?_⟩
  rw [mul_div_assoc,mul_div_assoc]
  linarith only [hm,floor_margin (k_four hK) hu]

end LogRank.TaperFlow
