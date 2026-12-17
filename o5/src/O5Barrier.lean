module

public import MAISSelectionExponentialEnvelope
public import MAISSelectionGaussianSupport

@[expose] public section

/-! No finite-time arrival at zero for the physical positive-decay dynamics.
A global upper bound on the normalized radial speed uses only pointwise
logit bounds and convex weights, not convergence or eventual face residence. -/
open Set Filter Topology MeasureTheory Real MAIS.Decay
open MAIS.SelectionRadial MAIS.SelectionEnergy MAIS.SelectionNormalizedFlow
  MAIS.SelectionRadialFlow MAIS.SelectionExponentialEnvelope
open scoped Interval NNReal
namespace MAIS.SelectionPositiveBarrier
noncomputable section
variable {I G : Type*} [Fintype I] [Fintype G] [Group G]

omit [Group G] in
theorem logit_bound (p : Params I G) (a b c : G) :
    |rawLogits p a b c| ≤ 2 * Fintype.card I * normSq p := by
  let r := radius p
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hp : ‖p‖ ≤ r := (Real.le_sqrt (norm_nonneg _) (normSq_nonneg _)).mpr (norm_sq_le_normSq _)
  simp only [Prod.norm_def,max_le_iff,pi_norm_le_iff_of_nonneg hr,Real.norm_eq_abs] at hp
  have H (i : I) :
      |p.2.2 i c * max 0 (p.1 i a + p.2.1 i b)| ≤ r * (2*r) := by
    rw [abs_mul,abs_of_nonneg (le_max_left 0 (p.1 i a + p.2.1 i b))]
    apply mul_le_mul (hp.2.2 i c) _ (le_max_left _ _) hr
    apply max_le (by linarith)
    linarith [(abs_le.mp (hp.1 i a)).2,(abs_le.mp (hp.2.1 i b)).2]
  unfold rawLogits networkLogits
  calc
    _ ≤ ∑ i, |p.2.2 i c * max 0 (p.1 i a + p.2.1 i b)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : I, r * (2*r) := Finset.sum_le_sum fun i _ => H i
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,show r*(2*r)=2*r^2 by ring,radius_sq];ring

theorem slope_bound (rate : ℝ) (p : Params I G) (t : ℝ) :
    logitSlope rate p t ≤ (4 * Fintype.card I + rate) * normSq p := by
  let K := 2 * Fintype.card I * normSq p
  have Bound (a b : G) : tiltedMean (rawLogits p a b) t ≤ K := by
    unfold tiltedMean
    rw [div_le_iff₀ (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty),Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) (logit_bound p a b j)) (exp_pos _).le
  have hrow (a b : G) :
      tiltedMean (rawLogits p a b) t - rawLogits p a b (a*b) ≤ 2*K := by
    linarith [Bound a b,(abs_le.mp (logit_bound p a b (a*b))).1]
  have hM : tableMean (fun a b => tiltedMean (rawLogits p a b) t - rawLogits p a b (a*b)) ≤ 2*K := by
    have hC : 0 < (Fintype.card G : ℝ)^2 := by positivity
    unfold tableMean
    rw [div_le_iff₀ hC]
    have h := Finset.sum_le_sum (s:=Finset.univ) fun a _ =>
      Finset.sum_le_sum (s:=Finset.univ) fun b _ => hrow a b
    refine h.trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ,nsmul_eq_mul]
    ring
  rw [logitSlope]
  dsimp [K] at hM
  linarith

def Traj (rate : ℝ) (p v : ℝ → Params I G) :=
    ContinuousOn p (Ici 0) ∧
    (∀ᵐ t : ℝ, 0 < t → HasDerivAt p (v t) t) ∧
    (∀ᵐ t : ℝ, 0 < t → -euclideanCovector (v t) ∈ clarke rate (p t)) ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → (∫ t in a..b, v t) = p b - p a)

theorem no_zero {rate : ℝ} {p v : ℝ → Params I G} (h : Traj rate p v)
    (h0 : 0 < normSq (p 0)) {t : ℝ} (ht : 0 ≤ t) : 0 < normSq (p t) := by
  obtain ⟨hp,hv,hf,hI⟩ := h
  have hloc := locallyLipschitzOn_normSq_of_integral_velocity rate 0 p v hp hv hf hI
  let C := 4 * (4 * Fintype.card I + rate)
  have h' := exponential_envelope (s:=fun t => -normSq (p t)) (c:=C) (T:=0)
    (s':=fun t => 4 * logitSlope rate (p t) 1) le_rfl ht hloc.neg ?_
  · have hh : 0 < normSq (p 0) * exp (-C*t) := mul_pos h0 (exp_pos _)
    rw [sub_zero,neg_mul] at h'
    linarith
  filter_upwards [ae_hasDerivAt_normSq_on_tail rate 0 p v hv hf] with t ht
  intro htp
  have ht' := (ht htp).neg
  have hn := mul_le_mul_of_nonneg_left (slope_bound rate (p t) 1) (by norm_num : (0:ℝ) ≤ 4)
  refine ⟨?_,?_⟩
  · convert ht' using 1; ring
  · change 4 * logitSlope rate (p t) 1 ≤ -C * -normSq (p t)
    rw [neg_mul_neg]
    unfold C
    simpa only [mul_assoc] using hn

theorem gap_barrier {rate k : ℝ} (hk : 0 ≤ k) {p v : ℝ → Params I G}
    (h : Traj rate p v) (h0 : 0 < normSq (p 0))
    (hs : energyGap rate (p 0) ≤ k) {T : ℝ} (hT : 0 ≤ T) :
    energyGap rate (p T) ≤ k := by
  by_contra! ht
  let u (t : ℝ) := energyGap rate (p t)
  have h' := h
  obtain ⟨hp,hvel,hflow,hFTC⟩ := h'
  have hlip (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      ∃ L : ℝ≥0, LipschitzOnWith L u (Icc a b) := by
    obtain ⟨K,hK⟩ := trajectory_lipschitz_of_integral_velocity rate 0 p v hp hvel hflow ha hab
      (fun a' b' ha' _ hab' => hFTC a' b' (ha.trans ha'.1) hab')
    exact lipschitzOnWith_energyGap_of_trajectory rate p hab hK
      (fun _ hh => no_zero h h0 (ha.trans hh.1))
  obtain ⟨L,hL⟩ := hlip 0 T le_rfl hT
  let A := Icc 0 T ∩ u ⁻¹' Iic k
  have hA : IsCompact A := isCompact_Icc.of_isClosed_subset
    (hL.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨a,ha⟩ := hA.exists_isGreatest ⟨0,⟨le_rfl,hT⟩,hs⟩
  obtain ⟨L',hL'⟩ := hlip a T ha.1.1.1 ha.1.1.2
  have hder : ∀ᵐ t : ℝ, t ∈ Ioo a T → HasDerivAt u (deriv u t) t ∧ deriv u t ≤ 0 := by
    filter_upwards [ae_energyGap_normalized_on_tail rate 0 p v hp hvel hflow] with t ht ht'
    have ht0 := ha.1.1.1.trans_lt ht'.1
    have hpos := no_zero h h0 ht0.le
    obtain ⟨d,s,_,_,hd,heq⟩ := ht ht0 hpos
    have habove : k < u t := by
      by_contra! hle
      exact ht'.1.not_ge (ha.2 (show t ∈ A from ⟨⟨ht0.le,ht'.2.le⟩,hle⟩))
    have hn := scaleDerivative_nonneg rate (p t) hpos
    have hsn : s ≤ 0 := by
      rw [heq]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (add_nonneg (hk.trans habove.le) (mul_nonneg hpos.le hn))
    refine ⟨hd.differentiableAt.hasDerivAt,?_⟩
    rw [hd.deriv]
    exact add_nonpos (neg_nonpos.mpr (normSq_nonneg d)) (mul_nonpos_of_nonneg_of_nonpos hn hsn)
  obtain ⟨hint,he⟩ := MAIS.SelectionSlowTime.integral_eq_sub_of_lipschitzOn ha.1.1.2 hL'
    (hder.mono fun _ h ht => (h ht).1)
  have hn : (deriv u) ≤ᵐ[volume.restrict (Icc a T)] fun _ => (0:ℝ) := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hder] with t ht' hp'
    exact (hp' ht').2
  have H := intervalIntegral.integral_mono_ae_restrict ha.1.1.2 hint intervalIntegrable_const hn
  rw [he, intervalIntegral.integral_const, smul_zero,sub_nonpos] at H
  exact ht.not_ge (H.trans ha.1.2)

end
end MAIS.SelectionPositiveBarrier
#print axioms MAIS.SelectionPositiveBarrier.no_zero
#print axioms MAIS.SelectionPositiveBarrier.gap_barrier
