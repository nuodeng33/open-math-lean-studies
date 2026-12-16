import ParityRecurrentPartial

/-! Exact gate motion for the two real masks. The quadratic correction
has the same sign for either readout, including near a switching face. -/
noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail
open Mixed Finset Real Filter MeasureTheory
open scoped Topology
attribute [local irreducible] live
attribute [local instance] netHaar

def normal (M : Finset Site) (t : Site) : ℝ :=
  ∑ i ∈ M, weight eps i / 2 * label i * ip (x i) (x t)
def actual (M : Finset Site) (t : Site) (S : State) : ℝ :=
  ∑ i ∈ M, Mixed.residual eps S i * label i * ip (x i) (x t)

theorem switch_normal {M : Finset Site} {t : Site} (ht : t ∉ M) :
    label t * normal (insert t M) t =
      label t * normal M t + weight eps t / 2 * ip (x t) (x t) := by
  classical
  have h : label t ^ 2 = 1 := by rw [←sq_abs,abs_label,one_pow]
  rw [normal, sum_insert ht, normal]
  linear_combination (weight eps t / 2 * ip (x t) (x t)) * h

private theorem exact_flow (S : State) (i : Site) :
    Mixed.residual eps S i * label i =
      weight eps i / 2 * label i -
      weight eps i * a S * max (g (u S) i) 0 *
        bend (label i * (a S * max (g (u S) i) 0)) := by
  let h := max (g (u S) i) 0
  have hY : label i ^ 2 = 1 := by rw [←sq_abs,abs_label,one_pow]
  have h1 : label i * f S (x i) = label i * (a S * h) := by
    unfold f
    rw [Fin.sum_univ_one]
    rfl
  have hh := bend_eq (label i * (a S * h))
  change _ = weight eps i / 2 * label i - weight eps i * a S * h *
    bend (label i * (a S * h))
  unfold Mixed.residual
  rw [h1,div_eq_mul_inv]
  unfold decay at hh
  simp only [one_div] at hh
  linear_combination (weight eps i * label i)*hh -
    weight eps i * a S * h * bend (label i * (a S * h))*hY

theorem bend_nonnegative (z : ℝ) : 0 ≤ bend z := by
  rcases lt_trichotomy z 0 with h|rfl|h
  · have hn : decay z ≥ 1/2 := by
      have hp := exp_lt_one_iff.mpr h
      have h0 := exp_pos z
      unfold decay
      exact (le_div_iff₀ (by linarith)).mpr (by linarith)
    have hh := bend_eq z
    by_contra! hn'
    linarith only [hh,mul_pos_of_neg_of_neg h hn',hn]
  · have hd : HasDerivAt decay (-(1/4)) 0 := by
      have hh := (hasDerivAt_const (0:ℝ) (1:ℝ)).div
        ((Real.hasDerivAt_exp 0).const_add (1:ℝ)) (by norm_num)
      norm_num at hh ⊢
      exact hh
    rw [bend,dslope_same,hd.deriv];norm_num
  · have hn : decay z ≤ 1/2 := by
      have hp := one_lt_exp_iff.mpr h
      have h0 := exp_pos z
      unfold decay
      exact (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hh := bend_eq z
    by_contra! hn'
    linarith only [hh,mul_neg_of_pos_of_neg h hn',hn]

def correction (M : Finset Site) (t : Site) (S : State) : ℝ :=
  ∑ i ∈ M, weight eps i * max (g (u S) i) 0 *
    bend (label i * (a S * max (g (u S) i) 0)) * ip (x i) (x t)

theorem correction_nonneg (M : Finset Site) (t : Site) (S : State) :
    0 ≤ correction M t S := by
  apply sum_nonneg
  intro i _
  have hw := weight_pos input.2.2.1 input.2.2.2.1.le i
  have hp : 0 ≤ ip (x i) (x t) := by unfold ip x;positivity
  exact mul_nonneg (mul_nonneg (mul_nonneg hw.le (le_max_right _ _))
    (bend_nonnegative _)) hp

theorem gate_step (η : ℝ) (S : State) (t : Site) :
    let M := live L (u S)
    g (u (update L eps η S)) t =
      g (u S) t + η * a S * normal M t -
        η * (a S)^2 * correction M t S := by
  dsimp only
  unfold g
  rw [full_gate]
  have hs : actual (live L (u S)) t S = normal (live L (u S)) t -
      a S * correction (live L (u S)) t S := by
    unfold actual normal correction
    rw [mul_sum,←sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [exact_flow]
    ring
  change gate (u S) (x t) + η * a S * actual (live L (u S)) t S = _
  rw [hs];ring

theorem gate_step_of_zero {η : ℝ} (he : 0 ≤ η) {S : State} {t : Site}
    (hs : normal (live L (u S)) t = 0) :
    g (u (update L eps η S)) t ≤ g (u S) t := by
  rw [gate_step,hs]
  linarith only [mul_nonneg (mul_nonneg he (sq_nonneg (a S))) (correction_nonneg (live L (u S)) t S)]

theorem actual_limit {Y : ℕ → State} {U : Hidden} (ha : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) (M : Finset Site) (t : Site) :
    Tendsto (fun n => actual M t (Y n)) atTop (𝓝 (normal M t)) := by
  unfold actual normal
  apply tendsto_finset_sum
  intro i _
  exact ((residual_limit ha hu i).mul_const _).mul_const _

theorem eventual_mask_eq {Y : ℕ → State} {U : Hidden} {t : Site}
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U))
    (ht : g U t = 0) (huniq : ∀ j, j ≠ t → g U j ≠ 0) :
    ∀ᶠ n in atTop, live L (u (Y n)) =
      if 0 < g (u (Y n)) t then insert t (live L U) else live L U := by
  classical
  have h0 : t ∉ live L U := by rw [mem_live,ht];exact lt_irrefl _
  filter_upwards [unique_tie_two_masks hu ht huniq] with n hn
  rcases hn with h|h
  · rw [if_neg (fun hp => h0 (h ▸ mem_live.mpr hp))]
    exact h
  · rw [if_pos (mem_live.mp (h.symm ▸ mem_insert_self ..))]
    exact h

theorem zero_inactive_gives_fixed {η : ℝ} {Y : ℕ → State} {U : Hidden} {t : Site}
    (he : 0 ≤ η) (hy : motion η Y) (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U))
    (ht : g U t = 0) (huniq : ∀ j, j ≠ t → g U j ≠ 0)
    (h0 : normal (live L U) t = 0) :
    ∃ M, ∀ᶠ n in atTop, live L (u (Y n)) = M := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventual_mask_eq hu ht huniq)
  by_cases hx : ∃ n ≥ N, g (u (Y n)) t ≤ 0
  · obtain ⟨n,hn,hg⟩ := hx
    have hp (k : ℕ) (hk : n ≤ k) : g (u (Y k)) t ≤ 0 := by
      induction k,hk using Nat.le_induction with
      | base => exact hg
      | succ k hkn ih =>
        have hm := hN k (hn.trans hkn)
        rw [if_neg ih.not_gt] at hm
        rw [hy k]
        exact (gate_step_of_zero he (by rw [hm,h0])).trans ih
    exact ⟨live L U,eventually_atTop.mpr ⟨n,fun k hk => by
      rw [hN k (hn.trans hk),if_neg (hp k hk).not_gt]⟩⟩
  · push Not at hx
    exact ⟨insert t (live L U),eventually_atTop.mpr ⟨N,fun n hn => by
      rw [hN n hn,if_pos (hx n hn)]⟩⟩

/-- No expanding certificate is assumed here. This is a true exclusion
of the inactive-zero case for the specified physical map and measure. -/
theorem ae_no_zero_inactive {η : ℝ} (he : 0 < η) :
    ∀ᵐ S : State ∂volume, ∀ U, VisibleEnd η S U → energy (unpack S) ≤ 47/η →
      ∀ t : Site, g U t = 0 → (∀ j, j ≠ t → g U j ≠ 0) → normal (live L U) t ≠ 0 := by
  filter_upwards [no_frozen_endpoint he] with S hS U hv hE t ht huniq h0
  have ⟨hy,_,_,ha,hu⟩ := hv.1
  obtain ⟨i,_,hi⟩ := hv.2.2.2.2.2.2.2.2 hE
  exact hS U ha hu ⟨i,hi⟩ (zero_inactive_gives_fixed he.le hy hu ht huniq h0)

theorem opposite_pair_mask {η : ℝ} {Y : ℕ → State} {U : Hidden} {t : Site}
    (he : 0 < η) (hy : motion η Y) (ha : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U))
    (ht : g U t = 0) (huniq : ∀ j, j ≠ t → g U j ≠ 0)
    (ho : label t * normal (live L U) t < 0)
    (hi : 0 < label t * normal (insert t (live L U)) t) :
    ∀ᶠ n in atTop, 0 < label t * a (Y n) →
      live L (u (Y (n+1))) = live L (u (Y n)) := by
  classical
  have e := eventual_mask_eq hu ht huniq
  have en := ((tendsto_add_atTop_iff_nat 1).mpr tendsto_id).eventually e
  filter_upwards [e,en,
    ((actual_limit ha hu (live L U) t).const_mul (label t)).eventually (gt_mem_nhds ho),
    ((actual_limit ha hu (insert t (live L U)) t).const_mul (label t)).eventually (lt_mem_nhds hi)]
    with n hm hnext hdn hdp hb
  have hlabel : label t ^ 2 = 1 := by rw [←sq_abs,abs_label,one_pow]
  have hstep : g (u (Y (n+1))) t = g (u (Y n)) t +
      η * (label t * a (Y n)) * (label t * actual (live L (u (Y n))) t (Y n)) := by
    rw [hy n, g, full_gate]
    change _ = gate (u (Y n)) (x t) + _
    unfold actual
    linear_combination -η * a (Y n) * (∑ i ∈ live L (u (Y n)),
      Mixed.residual eps (Y n) i * label i * ip (x i) (x t)) * hlabel
  change live L (u (Y (n+1))) =
      if 0 < g (u (Y (n+1))) t then insert t (live L U) else live L U at hnext
  by_cases hp : 0 < g (u (Y n)) t
  · rw [if_pos hp] at hm
    rw [hm] at hstep
    have hp' := add_pos hp (mul_pos (mul_pos he hb) hdp)
    rw [hstep,if_pos hp'] at hnext
    exact hnext.trans hm.symm
  · rw [if_neg hp] at hm
    rw [hm] at hstep
    have hp' := add_nonpos (le_of_not_gt hp) (mul_nonpos_of_nonneg_of_nonpos
      (mul_pos he hb).le hdn.le)
    rw [hstep,if_neg hp'.not_gt] at hnext
    exact hnext.trans hm.symm

#print axioms ae_no_zero_inactive
#print axioms opposite_pair_mask
end MAIS.CoinLine.Parity.SingleTail
