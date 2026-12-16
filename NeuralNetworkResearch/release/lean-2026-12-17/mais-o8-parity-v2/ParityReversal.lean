import ParityAvoid

/-! An alternating trajectory with convergent hidden vector automatically
    has vanishing readout. In fact |a|² ≤ M |Δt| on each crossing. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter Real
open scoped Topology

theorem crossing_estimate {x y : ℝ} (h : 0 < y ↔ ¬0 < x) : |x| ≤ |y-x| := by
  by_cases hx : 0 < x
  · have hy := le_of_not_gt (mt h.mp (not_not.mpr hx))
    rw [abs_of_pos hx,abs_of_nonpos (by linarith : y-x ≤ 0)]
    linarith
  · have hy := h.mpr hx
    rw [abs_of_nonpos (le_of_not_gt hx),abs_of_pos (by linarith : 0 < y-x)]
    linarith

theorem reverse_estimate {η M : ℝ} (he : 0 < η) (hM : 0 < M) {S : State}
    (h : ∀ i : Site, |g (u S) i| ≤ M)
    (hr : 0 < a (update L eps η S) ↔ ¬0 < a S) :
    (a S)^2 ≤ M * |sep (u (update L eps η S)) - sep (u S)| := by
  have h0 := (crossing_estimate hr).trans (read_increment he hM h).2
  have hd : 0 ≤ diss S := sum_nonneg fun i _ =>
    (res_pos input.2.2.1 input.2.2.2.1.le S i).le.trans (flux_lower S i)
  rw [sep_step,add_sub_cancel_left,abs_mul,abs_mul,abs_of_pos he,abs_of_nonneg hd]
  rw [← sq_abs,sq]
  linarith [mul_le_mul_of_nonneg_right h0 (abs_nonneg (a S))]

theorem alternating_zero {η : ℝ} (he : 0 < η) {Y : ℕ → State}
    (hy : motion η Y) (hr : Alternates Y) {U : Hidden}
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) :
    Tendsto (fun n => a (Y n)) atTop (𝓝 0) := by
  obtain ⟨M,hM,hg⟩ := bounded_gates hu
  have ht : Tendsto (ts Y) atTop (𝓝 (sep U)) :=
    hu.snd_nhds.snd_nhds.sub hu.snd_nhds.fst_nhds
  have hd : Tendsto (fun n => M*|ts Y (n+1) - ts Y n|) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self,abs_zero,mul_zero] using
      (((ht.comp (tendsto_add_atTop_nat 1)).sub ht).abs.const_mul M)
  have ha : Tendsto (fun n => (a (Y n))^2) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=(0:ℝ))) hd
    · exact Eventually.of_forall fun n => sq_nonneg _
    filter_upwards [hr] with n hn
    unfold ts
    rw [hy]
    rw [hy] at hn
    exact reverse_estimate he hM (hg n) hn
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [sqrt_sq_eq_abs,sqrt_zero,Real.norm_eq_abs] using ha.sqrt

end MAIS.CoinLine.Parity
