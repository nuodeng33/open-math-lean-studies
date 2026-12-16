import ParityLower

/-! Summable squared readouts alone give hidden convergence. We do not
    assume a bounded orbit or any stabilization/minimality of tied sets. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Filter Real MeasureTheory
open scoped Topology

variable {η : ℝ} {Y : ℕ → State}

theorem imbalance_cost (he : 0 < η) (he' : η ≤ ηA) (S : State) :
    imbalance (update L eps η S) - imbalance S + (a (update L eps η S)-a S)^2 ≤ (a S)^2 := by
  let V := update L eps η S
  have hh (x y : ℝ) (h : |x-y| ≤ |a S|/4) :
      (x-y)^2 ≤ (a S)^2/16 := by
    have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs,div_pow,sq_abs] at h'
    norm_num at h'
    exact h'
  have h0 : |(u V).1 - (u S).1| ≤ |a S|/4 := by
    have hg := axis_bound he he' S (fun _ => 1) (by intro _; norm_num)
    simp only [mul_one] at hg
    change |(u S).1+η*a S*(∑ i ∈ live L (u S), flow S i)-(u S).1| ≤ _
    rwa [add_sub_cancel_left]
  have h1 : |(u V).2.1 - (u S).2.1| ≤ |a S|/4 := by
    change |(u S).2.1+η*a S*(∑ i ∈ live L (u S), flow S i * (p i:ℝ))-(u S).2.1| ≤ _
    rw [add_sub_cancel_left]
    apply axis_bound he he' S
    intro i
    rw [Nat.abs_cast]
    exact_mod_cast (encoded i).1.trans (by decide : L ≤ 1655)
  have h2 : |(u V).2.2 - (u S).2.2| ≤ |a S|/4 := by
    change |(u S).2.2+η*a S*(∑ i ∈ live L (u S), flow S i * (c i:ℝ))-(u S).2.2| ≤ _
    rw [add_sub_cancel_left]
    apply axis_bound he he' S
    intro i
    rw [Nat.abs_cast]
    exact_mod_cast (encoded i).2.2.1.trans (by decide : L ≤ 1655)
  have hc := cancellation η S
  change imbalance V - imbalance S + (a V-a S)^2 ≤ _
  rw [show update L eps η S = V from rfl] at hc
  unfold imbalance
  linarith [hh _ _ h0, hh _ _ h1, hh _ _ h2,sq_nonneg (a S)]

def action (Y : ℕ → State) (n : ℕ) := ∑ i ∈ Finset.range n, (a (Y i))^2
def paid (Y : ℕ → State) := Summable (fun n => (a (Y n))^2)

theorem act_succ (Y : ℕ → State) (n : ℕ) :
    action Y (n+1) = action Y n + (a (Y n))^2 := Finset.sum_range_succ _ _

theorem paid_zero (h : paid Y) : Tendsto (fun n => a (Y n)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [sqrt_sq_eq_abs,sqrt_zero,Real.norm_eq_abs] using
    (Summable.tendsto_atTop_zero h).sqrt

theorem paid_cluster (he : 0 < η) (he' : η ≤ ηA) (hy : motion η Y) (h : paid Y) :
    ∃ U : Hidden, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => u (Y (φ n))) atTop (𝓝 U) := by
  let E := ∑' i, (a (Y i))^2
  have bound (n : ℕ) : imbalance (Y n) ≤ imbalance (Y 0) + action Y n := by
    induction n with
    | zero => simp [action]
    | succ k ih =>
      rw [act_succ,hy k]
      linarith [imbalance_cost he he' (Y k),sq_nonneg (a (update L eps η (Y k))-a (Y k))]
  have hc (n : ℕ) : u (Y n) ∈ Metric.closedBall (0 : Hidden) (1+imbalance (Y 0)+E) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    have hm : action Y (n+1) ≤ E :=
      Summable.sum_le_tsum _ (fun i _ => sq_nonneg _) h
    rw [act_succ] at hm
    have ht : size (u (Y n)) = imbalance (Y n) + a (Y n)^2 := by unfold size imbalance;ring
    linarith [bound n,size_ge (u (Y n)),sq_nonneg (‖u (Y n)‖-1/2)]
  obtain ⟨U,_,φ,hφ,hu⟩ := (isCompact_closedBall _ _).tendsto_subseq hc
  exact ⟨U,φ,hφ,hu⟩

theorem paid_converges (he : 0 < η) (he' : η ≤ ηA) (hy : motion η Y) (h : paid Y) :
    ∃ U : Hidden, Tendsto (fun n => u (Y n)) atTop (𝓝 U) := by
  obtain ⟨U,φ,hφ,hu⟩ := paid_cluster he he' hy h
  have ha := paid_zero h
  have hb := cluster_balance he hy ha hφ hu
  let K := 1+2*η*coef U
  let E := ∑' i, (a (Y i))^2
  let A := fun n => -(a (Y n))^2-K*action Y n
  have ht : Tendsto (action Y) atTop (𝓝 E) := (Summable.hasSum h).tendsto_sum_nat
  have hcor : Tendsto A atTop (𝓝 (-(0:ℝ)^2 - K*E)) := (ha.pow 2).neg.sub (ht.const_mul K)
  have hs : Tendsto (fun n => size (u (Y (φ n))-U)) atTop (𝓝 0) := by
    have hc : Continuous (fun V : Hidden => size (V-U)) := by
      unfold size
      fun_prop
    have hz := (hc.tendsto U).comp hu
    simpa only [Function.comp_apply,sub_self,size,Prod.fst_zero,Prod.snd_zero,
      zero_pow (by decide : 2 ≠ 0),add_zero] using hz
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff_ball.mp (near_nhds U)
  refine ⟨U,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  set d := min ε δ
  have hd : 0 < d := lt_min hε hδ
  have hsmall (n : ℕ) (hn : size (u (Y n)-U) < d^2) : dist (u (Y n)) U < d := by
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hd.le ((size_ge _).trans_lt hn)
  have hh' := scalar_trap (f:=fun n => size (u (Y n)-U)) hφ hs hcor (sq_pos_of_pos hd) (by
    intro n hn
    have hx : Near U (u (Y n)) :=
      hh _ (Metric.mem_ball.mpr ((hsmall n hn).trans_le (min_le_right ..)))
    dsimp only
    have hI := imbalance_cost he he' (Y n)
    have hJ := (abs_le.mp (projection_bound hb he hx)).1
    have ht' (S : State) : size (u S-U) =
        imbalance S + a S^2 + size U-2*dot U (u S) := by
      simp only [size,imbalance,dot,Prod.fst_sub,Prod.snd_sub]
      ring
    unfold A K
    rw [act_succ,hy n,ht',ht']
    linarith [sq_nonneg (a (update L eps η (Y n))-a (Y n))])
  exact hh'.mono fun n hn => (hsmall n hn).trans_le (min_le_left ..)

def ActionInput (η : ℝ) :=
  ∀ᵐ S : State ∂volume, Reverses (fun n => Z η n S) → paid (fun n => Z η n S)

theorem lower_of_action : ∀ᶠ η : ℝ in 𝓝 (0:ℝ), 0 < η → ActionInput η → LowerInput η rate := by
  filter_upwards [prelower,gt_mem_nhds admissible_positive] with η hp he'
  intro he hi
  filter_upwards [clean_readouts η,hi] with S ha hj
  intro Y hr
  have hm : motion η Y := physical_motion η S
  have hz := paid_zero (hj hr)
  obtain ⟨U,hu⟩ := paid_converges he (lt_min_iff.mp he').1.le hm (hj hr)
  exact ⟨hz,U,hu,hp he hm ha hr hz hu⟩

theorem limits_of_action : ∀ᶠ η : ℝ in 𝓝 (0:ℝ), 0 < η → ActionInput η →
    ∀ σ : ℝ, 0 < σ → Tendsto (fun k => q η σ (2*k)) atTop (𝓝 (limitMass η σ 0)) ∧
    Tendsto (fun k => q η σ (2*k+1)) atTop (𝓝 (limitMass η σ 1)) := by
  filter_upwards [lower_of_action,gt_mem_nhds admissible_positive] with η hp he'
  intro he hi σ hσ
  obtain ⟨hx,hy⟩ := lt_min_iff.mp he'
  exact limits_of_lower he hx.le hy (hp he hi) hσ

end MAIS.CoinLine.Parity
