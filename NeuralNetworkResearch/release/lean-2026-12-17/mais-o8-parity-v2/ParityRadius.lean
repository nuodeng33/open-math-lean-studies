import ParityVisible

/-! Backwards energy localization at any balanced endpoint, including a
whole family of nearby endpoints. The center need not share a mask. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Real Filter
open scoped Topology
variable {η A : ℝ} {Y : ℕ → State} {U V : Hidden}

theorem bend_nn (x : ℝ) : 0 ≤ bend x := by
  have h0 : decay 0 = 1/2 := by norm_num [decay]
  rcases lt_trichotomy x 0 with hx|rfl|hx
  · exact nonneg_of_mul_nonpos_right (by rw [bend_eq,←h0];exact sub_nonpos.mpr (decay_anti hx.le)) hx
  · have ht : Tendsto bend (𝓝 (0:ℝ)) (𝓝 (bend 0)) :=
      (show ContinuousAt (dslope decay 0) 0 from continuousAt_dslope_same.mpr
       (show DifferentiableAt ℝ decay 0 by unfold decay;fun_prop (disch:=positivity))).neg
    rw [tendsto_nhds_unique ht bend_zero];norm_num
  · exact nonneg_of_mul_nonneg_right (by rw [bend_eq,←h0];exact sub_nonneg.mpr (decay_anti hx.le)) hx

theorem cross_nn (he : 0 < η) (V : Hidden) (S : State) : 0 ≤ crossQ η V S := by
  apply mul_nonneg he.le
  apply sum_nonneg
  intro i _
  exact mul_nonneg (mul_nonneg (mul_nonneg (weight_pos input.2.2.1 input.2.2.2.1.le i).le
    (le_max_right _ _)) (le_max_right _ _)) (bend_nn _)

theorem radius_control (he : 0 < η) (he' : η ≤ ηA) (S : State) :
    ‖u (update L eps η S)-u S‖ ≤ |a S| := by
  apply le_of_sq_le_sq _ (abs_nonneg _)
  refine le_trans (size_ge _) ((size_cap he S).trans ?_)
  have hp : η ≤ 1/2000 := he'.trans (by norm_num [ηA])
  have ht := (τ_le he (le_refl |a S|)).trans (mul_le_mul_of_nonneg_right hp (abs_nonneg _))
  have h := pow_le_pow_left₀ (τ_nn he S) ht 2
  rw [mul_pow] at h
  linarith [sq_nonneg |a S|]

def progress (Y : ℕ → State) (n : ℕ) := ∑ i ∈ range n, a (Y i)^2

theorem progress_nn (Y : ℕ → State) (n : ℕ) : 0 ≤ progress Y n :=
  sum_nonneg fun i _ => sq_nonneg _

theorem local_control (he : 0 < η) (he' : η ≤ ηA) (ht : Tight η)
    (A : ℝ) (hb : balanced V) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ Y U, ToEnd η Y U → energy (unpack (Y 0)) ≤ A →
      size (U-V) < δ → energy (unpack (Y 0)) - size U < δ →
      ∀ n, distSq V (Y n) < ε := by
  obtain ⟨d,hd,hh⟩ := ht.2 A
  obtain ⟨s,hs,hn⟩ := Metric.eventually_nhds_iff_ball.mp (near_nhds V)
  set r := min s (√ε)
  have hr : 0 < r := lt_min hs (sqrt_pos_of_pos hε)
  have hr1 : r^2 ≤ ε := by
    exact (pow_le_pow_left₀ hr.le (min_le_right s _) 2).trans (sq_sqrt hε.le).le
  refine ⟨min (r^2/16) (d * (r^2/64)), by positivity,?_⟩
  intro Y U hy hi hu hz
  have h1 (n : ℕ) : progress Y n < r^2/64 :=
    lt_of_mul_lt_mul_left ((hh Y U hy hi n).trans_lt (hz.trans_le (min_le_right _ _))) hd.le
  have h2 (n : ℕ) : |a (Y n)| < r/2 := by
    have hp := h1 (n+1)
    rw [progress,sum_range_succ] at hp
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (by
      rw [sq_abs]; linarith [show 0 ≤ ∑ i ∈ range n, a (Y i)^2 from progress_nn Y n,sq_pos_of_pos hr])
  let f (n : ℕ) := distSq V (Y n) + 4*progress Y n
  have h3 (n : ℕ) (h : f (n+1) < r^2/4) : f n < r^2/4 := by
    have hstep := radius_control he he' (Y n)
    rw [←hy.1 n,norm_sub_rev] at hstep
    have hl : ‖u (Y (n+1)) - V‖ < r/2 := by
      unfold f distSq at h
      apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
      linarith [size_ge (u (Y (n+1))-V),progress_nn Y (n+1),sq_nonneg (a (Y (n+1)))]
    have hc : Near V (u (Y n)) := by
      apply hn
      rw [Metric.mem_ball,dist_eq_norm]
      exact lt_of_lt_of_le (lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ _ _)
        ((add_lt_add (hstep.trans_lt (h2 n)) hl).trans_eq (add_halves r))) (min_le_left _ _)
    have heq := energy_exact η hb hc
    rw [←hy.1 n] at heq
    have ht' := mul_nonneg (cross_nn he V (Y n)) (sq_nonneg (a (Y n)))
    unfold f progress at h ⊢
    rw [sum_range_succ] at h
    linarith [sq_nonneg (a (Y n) + a (Y (n+1))),size_ge (u (Y (n+1))-u (Y n)),
      sq_nonneg ‖u (Y (n+1))-u (Y n)‖]
  have hc : Continuous (fun W : Hidden => size (W-V)) := by unfold size;fun_prop
  have hd' : Tendsto (fun n => distSq V (Y n)) atTop (𝓝 (size (U-V))) := by
    simpa only [Function.comp_apply,distSq,zero_pow (by decide : 2 ≠ 0), add_zero] using
      (((hc.tendsto U).comp hy.2.2.2.2).add (hy.2.2.2.1.pow 2))
  intro n
  obtain ⟨m,hm,h⟩ := ((eventually_ge_atTop n).and
    (hd'.eventually (gt_mem_nhds (hu.trans_le (min_le_left _ _))))).exists
  have hf : f m < r^2/4 := by
    change distSq V (Y m) < r^2/16 at h
    unfold f; linarith [h1 m,sq_pos_of_pos hr]
  have heq : f n < r^2/4 := by
    clear h
    induction m, hm using Nat.le_induction with
    | base => exact hf
    | succ m hm ih => exact ih (h3 m hf)
  unfold f at heq
  linarith [progress_nn Y n,sq_pos_of_pos hr]

end MAIS.CoinLine.Parity
