import ParityLimits

/-! Terminal energy. The regularized scalar envelope is squeezed at a
balanced endpoint, so the cofinal potential estimate loses no constants. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Finset Mixed Real Filter
open scoped Topology
variable {C ρ δ η M₀ K W k M H σ T : ℝ} {Y : ℕ → State} {U : Hidden}

theorem slope_zero_limit (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U))
    (hb : balanced U) : Tendsto (fun n => slopeB 0 (Y n)) atTop (𝓝 0) := by
  have eq : (∑ i : Site, weight eps i * decay 0 * (label i*max (g U i) 0)) = 0 := by
    have hh : (∑ i : Site, weight eps i * label i * max (g U i) 0) = 0 := hb
    apply Eq.trans _ ((congrArg (fun x => decay 0*x) hh).trans (mul_zero _))
    dsimp only
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  simp only [slopeB,zero_mul,inputZ]
  conv_rhs => rw [←eq]
  apply tendsto_finset_sum
  intro i _
  exact (((g_limit hu i).max tendsto_const_nhds).const_mul _).const_mul _

theorem env_sandwich (hk : 0 < k) (S : State) :
    env hk S ≤ slopeB 0 S*a S + (slopeB 0 S)^2/(2*k) := by
  have ht := tangent_b S 0 (anchor hk S)
  rw [score_zero,sub_zero,sub_zero] at ht
  unfold env envAt
  rw [←sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right ht hk.le,
    sq_nonneg (slopeB 0 S-k*(anchor hk S-a S))]

theorem env_tends_zero (hk : 0 < k) (ha : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) (hb : balanced U) :
    Tendsto (fun n => env hk (Y n)) atTop (𝓝 0) := by
  have hg := slope_zero_limit hu hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le _ _
    (fun n => (env_bounds hk (Y n)).1) (fun n => env_sandwich hk (Y n))
  · simpa using (ha.pow 2).const_mul (-k/2)
  · simpa using (hg.mul ha).add ((hg.pow 2).div_const (2*k))

theorem regular_terminal (h : Smooth M₀ K W k η)
    (ha : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) (hb : balanced U) :
    Tendsto (fun n => regularI h (Y n)) atTop (𝓝 (size U)) := by
  have hi : Tendsto (fun n => imbalance (Y n)) atTop (𝓝 (size U)) := by
    have hm := (((hu.fst_nhds.pow 2).add (hu.snd_nhds.fst_nhds.pow 2)).add
      (hu.snd_nhds.snd_nhds.pow 2)).sub (ha.pow 2)
    simpa [imbalance,size] using hm
  have hg := env_tends_zero h.kpos ha hu hb
  simpa only [regularI,zero_pow (by decide : 2≠0),mul_zero,sub_zero] using
    (hi.sub (hg.const_mul (K*η))).sub ((ha.pow 2).const_mul (W/2*η))

theorem energy_row (S : State) : energy (unpack S) = size (u S)+(a S)^2 := by
  change (a S)^2+((u S).1^2+((u S).2.1^2+(u S).2.2^2)) = _
  unfold size
  ring

end MAIS.CoinLine.Parity
