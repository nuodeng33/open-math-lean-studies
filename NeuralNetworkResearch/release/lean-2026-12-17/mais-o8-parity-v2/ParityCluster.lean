import ParityLoss
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter Real Set
open scoped Topology

def EveryFlip (Y : ℕ → State) :=
  ∀ n, (0 < a (Y (n+1)) ↔ ¬0 < a (Y n))

theorem descent_data {η : ℝ} (he : 0 < η) (he' : η ≤ ηA)
    {Y : ℕ → State} (hy : motion η Y) (hr : EveryFlip Y) :
    ∃ b : ℝ, Tendsto (fun n => imbalance (Y n)) atTop (𝓝 b) ∧
      Tendsto (fun n => a (Y n)) atTop (𝓝 0) ∧
      ∃ U : Hidden, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n => u (Y (φ n))) atTop (𝓝 U) := by
  have hg (n : ℕ) : ‖u (Y n)‖^2/2 ≤ imbalance (Y n) := by
    apply coercive he he'
    rw [← hy n]
    exact hr n
  have hd (n : ℕ) : imbalance (Y (n+1)) + (a (Y n))^2/2 ≤ imbalance (Y n) := by
    have h := hr n
    rw [hy n] at h ⊢
    exact flip_loss he he' _ h
  have hm : Antitone (fun n => imbalance (Y n)) :=
    antitone_nat_of_succ_le fun n =>
      (le_add_of_nonneg_right (by positivity : 0 ≤ (a (Y n))^2/2)).trans (hd n)
  have hb : BddBelow (range (fun n => imbalance (Y n))) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact le_trans (by positivity) (hg n)
  have hi := tendsto_atTop_ciInf hm hb
  have ha : Tendsto (fun n => (a (Y n))^2) atTop (𝓝 0) := by
    have hc : Tendsto (fun n => 2 * (imbalance (Y n) - imbalance (Y (n+1)))) atTop (𝓝 0) := by
      simpa only [Function.comp_apply,sub_self,mul_zero] using
        (hi.sub ((tendsto_add_atTop_iff_nat 1).mpr hi)).const_mul 2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
      (fun n => sq_nonneg _) (by intro n;dsimp only;linarith [hd n])
  refine ⟨_,hi,?_,?_⟩
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [sqrt_sq_eq_abs,sqrt_zero,Real.norm_eq_abs] using ha.sqrt
  · have hc (n : ℕ) : u (Y n) ∈ Metric.closedBall (0 : Hidden) (1+2*imbalance (Y 0)) := by
      rw [Metric.mem_closedBall,dist_zero_right]
      have hh := hm (Nat.zero_le n)
      dsimp only at hh
      linarith [hg n, sq_nonneg (‖u (Y n)‖-1/2)]
    obtain ⟨U,_,φ,hφ,hu⟩ := (isCompact_closedBall _ _).tendsto_subseq hc
    exact ⟨U,φ,hφ,hu⟩

theorem cluster_balance {η : ℝ} (he : 0 < η) {Y : ℕ → State} (hy : motion η Y)
    (ha : Tendsto (fun n => a (Y n)) atTop (𝓝 0)) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {U : Hidden} (hu : Tendsto (fun n => u (Y (φ n))) atTop (𝓝 U)) :
    balanced U := by
  have ha' : Tendsto (fun n => a (Y (φ n))) atTop (𝓝 0) := ha.comp hφ.tendsto_atTop
  have hh : Tendsto (fun n => ∑ i : Site,
      Mixed.residual eps (Y (φ n)) i * label i * max (g (u (Y (φ n))) i) 0) atTop
      (𝓝 (∑ i : Site, weight eps i / 2 * label i * max (g U i) 0)) := by
    apply tendsto_finset_sum
    intro i _
    exact ((residual_limit (Y:=fun n => Y (φ n)) ha' hu i).mul_const _).mul
      ((g_limit (Y:=fun n => Y (φ n)) hu i).max tendsto_const_nhds)
  have hlim : Tendsto (fun n => a (Y (φ n+1))) atTop
      (𝓝 (0 + η * ∑ i : Site, weight eps i / 2 * label i * max (g U i) 0)) := by
    apply (ha'.add (hh.const_mul η)).congr'
    filter_upwards with n
    rw [hy,read_step]
  have hz := tendsto_nhds_unique hlim (((tendsto_add_atTop_iff_nat 1).mpr ha).comp hφ.tendsto_atTop)
  rw [zero_add] at hz
  have h := (mul_eq_zero.mp hz).resolve_left he.ne'
  unfold balanced
  rw [← mul_eq_zero_iff_left (show (1/2:ℝ) ≠ 0 by norm_num), Finset.mul_sum]
  apply Eq.trans _ h
  apply sum_congr rfl
  intro i _
  ring

end MAIS.CoinLine.Parity
