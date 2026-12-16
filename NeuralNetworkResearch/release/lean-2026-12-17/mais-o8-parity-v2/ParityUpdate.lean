import ParityClassify

/-! Physical endpoint identities. The readout update carries a factor
    [gate]₊, hence needs no differentiability across a gate switch. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter Real
open scoped Topology

abbrev a (S : State) := (S 0).1
abbrev u (S : State) := (S 0).2
def w (S : State) := gate (u S) (probe L)
def motion (η : ℝ) (Y : ℕ → State) := ∀ n, Y (n+1) = update L eps η (Y n)

theorem g_limit {Y : ℕ → State} {U : Hidden}
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) (i : Site) :
    Tendsto (fun n => g (u (Y n)) i) atTop (𝓝 (g U i)) :=
  (show Continuous (fun r => g r i) by unfold g gate; fun_prop).continuousAt.tendsto.comp hu

theorem residual_limit {Y : ℕ → State} {U : Hidden}
    (ha : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) (i : Site) :
    Tendsto (fun n => Mixed.residual eps (Y n) i) atTop (𝓝 (weight eps i / 2)) := by
  have h := ha.mul ((g_limit hu i).max (tendsto_const_nhds (x := (0:ℝ))))
  have he : Tendsto (fun n => f (Y n) (x i)) atTop (𝓝 0) := by
    simp only [f,Fin.sum_univ_one,term]
    simpa only [zero_mul] using h
  have hd : Tendsto (fun n => 1 + exp (label i * f (Y n) (x i))) atTop (𝓝 2) := by
    simpa only [mul_zero,Real.exp_zero,one_add_one_eq_two] using
      (tendsto_const_nhds (x := (1:ℝ))).add (he.const_mul (label i)).rexp
  exact tendsto_const_nhds.div hd (by norm_num)

theorem read_step (η : ℝ) (S : State) :
    a (update L eps η S) = a S + η * ∑ i : Site,
      Mixed.residual eps S i * label i * max (g (u S) i) 0 := by
  change a S + η * (∑ i ∈ live L (u S), Mixed.residual eps S i * label i * g (u S) i) = _
  unfold live MAIS.O8PureMask.active
  rw [sum_filter]
  apply congrArg (fun y => a S + η*y)
  apply sum_congr rfl
  intro i _
  rcases lt_or_ge 0 (g (u S) i) with h|h
  · rw [if_pos h,max_eq_left h.le]
  · rw [if_neg h.not_gt,max_eq_right h,mul_zero]

theorem finite_balance {η : ℝ} (hη : 0 < η) {Y : ℕ → State} (hy : motion η Y)
    {U : Hidden} (ha : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) : balanced U := by
  have lim : Tendsto (fun n => ∑ i : Site,
      Mixed.residual eps (Y n) i * label i * max (g (u (Y n)) i) 0) atTop
      (𝓝 (∑ i : Site, weight eps i / 2 * label i * max (g U i) 0)) := by
    apply tendsto_finset_sum
    intro i _
    exact ((residual_limit ha hu i).mul_const _).mul ((g_limit hu i).max tendsto_const_nhds)
  have hlim : Tendsto (fun n => a (Y (n+1))) atTop
      (𝓝 (0 + η * ∑ i : Site, weight eps i / 2 * label i * max (g U i) 0)) := by
    apply (ha.add (lim.const_mul η)).congr'
    filter_upwards with n
    rw [hy,read_step]
  have hz := tendsto_nhds_unique hlim ((tendsto_add_atTop_iff_nat 1).mpr ha)
  rw [zero_add] at hz
  have h := (mul_eq_zero.mp hz).resolve_left hη.ne'
  unfold balanced
  rw [← mul_eq_zero_iff_left (show (1/2:ℝ) ≠ 0 by norm_num), Finset.mul_sum]
  apply Eq.trans _ h
  apply sum_congr rfl
  intro i _
  ring

theorem pointwise_slope {S : State} (ha : 0 < a S) (i : Site) :
    Mixed.residual eps S i * label i * ip (x i) (probe L) ≤
    weight eps i / 2 * label i * ip (x i) (probe L) := by
  have hip : 0 ≤ ip (x i) (probe L) := by
    rw [input.2.2.2.2]; simp only [ip,x]; positivity
  apply mul_le_mul_of_nonneg_right _ hip
  have hw := weight_pos input.2.2.1 input.2.2.2.1.le i
  unfold Mixed.residual label
  split
  · rw [one_mul,mul_one,mul_one]
    apply div_le_div_of_nonneg_left hw.le (by norm_num)
    linarith [Real.one_le_exp (read_nonneg ha i)]
  · rw [neg_one_mul,mul_neg_one,mul_neg_one,neg_le_neg_iff]
    apply div_le_div_of_nonneg_left hw.le (by positivity)
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (read_nonneg ha i))]

theorem constant_mask_sign {Y : ℕ → State} {U : Hidden}
    (ha : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U))
    (hpos : ∀ᶠ n in atTop, 0 < a (Y n))
    (ht : ∀ i : Site, g U i ≠ 0) :
    (∀ᶠ n in atTop, 0 ≤ slope (Y n)) ∨ (∀ᶠ n in atTop, slope (Y n) ≤ 0) := by
  let F := live L U
  have he : ∀ᶠ n in atTop, live L (u (Y n)) = F := by
    have hj (i : Site) : ∀ᶠ n in atTop, 0 < g (u (Y n)) i ↔ 0 < g U i := by
      rcases lt_or_gt_of_ne (ht i) with h|h
      · filter_upwards [(g_limit hu i).eventually (gt_mem_nhds h)] with n hn
        exact iff_of_false hn.not_gt h.not_gt
      · filter_upwards [(g_limit hu i).eventually (lt_mem_nhds h)] with n hn
        exact iff_of_true hn h
    filter_upwards [eventually_all.mpr hj] with n hn
    apply Finset.ext
    intro i
    unfold F
    rw [mem_live,mem_live]; exact hn i
  have hs (S : State) : slope S =
      ∑ i ∈ live L (u S), Mixed.residual eps S i * label i * ip (x i) (probe L) := by
    unfold slope positives negatives
    rw [sum_filter,sum_filter,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [input.2.2.2.2]
    simp only [ip,x,fee,label,mul_zero,add_zero]
    by_cases hi : p i < c i <;> simp only [hi,not_true_eq_false,not_false_eq_true,if_true,if_false] <;> ring
  let K := ∑ i ∈ F, weight eps i / 2 * label i * ip (x i) (probe L)
  rcases le_or_gt K 0 with hk|hk
  · right
    filter_upwards [hpos,he] with n hn hh
    rw [hs,hh]
    exact le_trans (sum_le_sum (fun i _ => pointwise_slope hn i)) hk
  left
  have hl : Tendsto (fun n => ∑ i ∈ F, Mixed.residual eps (Y n) i * label i * ip (x i) (probe L))
      atTop (𝓝 K) := by
    apply tendsto_finset_sum
    intro i _
    exact ((residual_limit ha hu i).mul_const _).mul_const _
  filter_upwards [he,hl.eventually (lt_mem_nhds hk)] with n hn h
  rw [hs,hn]
  exact h.le

end MAIS.CoinLine.Parity
