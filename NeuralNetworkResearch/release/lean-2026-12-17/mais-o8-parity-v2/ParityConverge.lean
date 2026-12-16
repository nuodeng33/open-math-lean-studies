import ParityProjection
/-! A local scalar trap, valid even at non-isolated balanced endpoints. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter Real Set MeasureTheory
open scoped Topology

theorem scalar_trap {f h : ℕ → ℝ} {b : ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hs : Tendsto (fun n => f (φ n)) atTop (𝓝 0))
    (hh : Tendsto h atTop (𝓝 b)) {d : ℝ} (hd : 0 < d)
    (hm : ∀ n, f n < d → f (n+1) + h (n+1) ≤ f n + h n) :
    ∀ᶠ n in atTop, f n < d := by
  have hz : Tendsto (fun n => f (φ n) + h (φ n)) atTop (𝓝 b) := by
    simpa only [zero_add,Function.comp_apply] using hs.add (hh.comp hφ.tendsto_atTop)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hh.eventually
    (lt_mem_nhds (by linarith : b-d/2 < b)))
  obtain ⟨m,hm',hb⟩ := ((hφ.tendsto_atTop.eventually (eventually_ge_atTop k)).and
    (hz.eventually (gt_mem_nhds (by linarith : b < b+d/2)))).exists
  have bound (n : ℕ) (hn : φ m ≤ n) : f n + h n < b+d/2 := by
    induction n,hn using Nat.le_induction with
    | base => exact hb
    | succ n hn ih =>
      have h' : b-d/2 < h n := hk n (hm'.trans hn)
      exact lt_of_le_of_lt (hm n (by linarith)) ih
  apply eventually_atTop.mpr
  refine ⟨φ m,fun n hn => ?_⟩
  have h' : b-d/2 < h n := hk n (hm'.trans hn)
  linarith [bound n hn]

def correction (U : Hidden) (η : ℝ) (S : State) :=
  4 * η * coef U * imbalance S - (a S)^2

theorem distance_formula (U : Hidden) (η : ℝ) (S : State) :
    size (u S - U) + correction U η S =
      (1+4*η*coef U)*imbalance S + size U - 2*dot U (u S) := by
  simp only [size,correction,dot,imbalance,Prod.fst_sub,Prod.snd_sub]
  ring

theorem near_descent {η : ℝ} (he : 0 < η) (he' : η ≤ ηA) {S : State}
    (hr : 0 < a (update L eps η S) ↔ ¬ 0 < a S)
    {U : Hidden} (hb : balanced U) (hn : Near U (u S)) :
    size (u (update L eps η S) - U) + correction U η (update L eps η S) ≤
    size (u S - U) + correction U η S := by
  rw [distance_formula,distance_formula]
  have h1 := flip_loss he he' S hr
  have h2 := (abs_le.mp (projection_bound hb he hn)).1
  have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg he.le (coef_pos U))
  linarith [sq_nonneg (a S)]

theorem convergence_every_flip {η : ℝ} (he : 0 < η) (he' : η ≤ ηA)
    {Y : ℕ → State} (hy : motion η Y) (hr : EveryFlip Y) :
    ∃ U : Hidden, Tendsto (fun n => u (Y n)) atTop (𝓝 U) := by
  obtain ⟨b,hi,ha,U,φ,hφ,hu⟩ := descent_data he he' hy hr
  have hb := cluster_balance he hy ha hφ hu
  have hcor : Tendsto (fun n => correction U η (Y n)) atTop (𝓝 (4*η*coef U*b)) := by
    simpa only [correction,zero_pow (by decide : 2 ≠ 0),sub_zero] using
      (hi.const_mul (4*η*coef U)).sub (ha.pow 2)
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
    have hrn := hr n
    rw [hy n] at hrn ⊢
    exact near_descent he he' hrn hb hx)
  exact hh'.mono fun n hn => (hsmall n hn).trans_le (min_le_left ..)

theorem convergence_alternating {η : ℝ} (he : 0 < η) (he' : η ≤ ηA)
    {Y : ℕ → State} (hy : motion η Y) (hr : Alternates Y) :
    ∃ U : Hidden, Tendsto (fun n => u (Y n)) atTop (𝓝 U) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp hr
  let V : ℕ → State := fun n => Y (n+k)
  have hv : motion η V := by
    intro n
    simp only [V,Nat.add_right_comm n 1 k,hy (n+k)]
  have hf : EveryFlip V := by
    intro n
    simp only [V,Nat.add_right_comm n 1 k]
    exact hk _ (Nat.le_add_left _ _)
  obtain ⟨U,hu⟩ := convergence_every_flip he he' hv hf
  exact ⟨U,(tendsto_add_atTop_iff_nat k).mp hu⟩

def SignInput (η : ℝ) :=
  ∀ᵐ S : State ∂volume, Reverses (fun n => Z η n S) →
    Alternates (fun n => Z η n S)

theorem reversal_of_sign {η : ℝ} (he : 0 < η) (he' : η ≤ ηA)
    (h : SignInput η) : ReversalInput η := by
  filter_upwards [h] with S hs
  intro Y hY
  exact ⟨hs hY,convergence_alternating he he' (physical_motion η S) (hs hY)⟩

theorem limits_of_sign {η : ℝ} (he : 0 < η) (he' : η ≤ ηA)
    (h : SignInput η) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun k => q η σ (2*k)) atTop (𝓝 (limitMass η σ 0)) ∧
    Tendsto (fun k => q η σ (2*k+1)) atTop (𝓝 (limitMass η σ 1)) :=
  limits_of_reversal he he' (reversal_of_sign he he' h) hσ

end MAIS.CoinLine.Parity
