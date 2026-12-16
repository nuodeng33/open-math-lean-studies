import ParityChartC2Compact

/-! # The bounded actual survivor chart converges and controls the terminal drift.
This geometric series uses the physical paired amplitude, not the ideal amplitude. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

theorem chart_geometric_limit {r s : ℕ → ℝ} {ρ A : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (hA : 0 ≤ A) (hr : ∀ n, 0 ≤ r n)
    (hc : ∀ n, r (n+1) ≤ ρ*r n) (hs : ∀ n, |s (n+1)-s n| ≤ A*(r n)^2) :
    (∀ n, r n ≤ r 0*ρ^n) ∧ Tendsto r atTop (𝓝 0) ∧
      ∃ t, Tendsto s atTop (𝓝 t) ∧
         ∀ n, |s n-t| ≤ A*(r 0)^2*(ρ^2)^n/(1-ρ^2) := by
  have hb (n : ℕ) : r n ≤ r 0*ρ^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      refine (hc n).trans ((mul_le_mul_of_nonneg_left ih hρ).trans_eq ?_)
      rw [pow_succ]
      ring
  have hR : Tendsto r atTop (𝓝 0) := by
    apply squeeze_zero hr hb
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ hρ').const_mul (r 0)
  have hq : ρ^2 < 1 := by nlinarith [sq_nonneg (1-ρ)]
  have hD (n : ℕ) : dist (s n) (s (n+1)) ≤ (A*(r 0)^2)*(ρ^2)^n := by
    rw [dist_comm,Real.dist_eq]
    refine (hs n).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr n) (hb n) _) hA).trans_eq ?_)
    rw [mul_pow,←pow_mul,pow_mul' ρ n 2]
    ring
  obtain ⟨t,ht⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hq hD)
  exact ⟨hb,hR,t,ht,fun n => by simpa only [Real.dist_eq] using
    dist_le_of_le_geometric_of_tendsto _ _ hq hD ht n⟩

theorem chart_physical_limit_of_rows {η : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
    {r s σ : ℕ → ℝ} {x : ℕ → Plane} {Y : ℕ → State} {slim C : ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hrp : ∀ n, 0 < r n)
    (hs : Tendsto s atTop (𝓝 slim)) (hσ : ∀ n, |σ n| = 1)
    (hx : ∀ n, ‖planeH b (x n)‖ ≤ C)
    (hactual : ∀ n, unpack (Y n) = signedRow η b (σ n) (r n,s n,x n)) :
    Tendsto (fun n => a (Y n)) atTop (𝓝 0) ∧
      Tendsto (fun n => u (Y n)) atTop (𝓝 (terminal η slim)) := by
  have hm : ∀ n, a (Y n) = σ n*r n := fun n =>
    congrArg Prod.fst (hactual n)
  have hu : ∀ n, u (Y n) = terminal η (s n)+(sideScale η*r n) • planeH b (x n) := fun n =>
    congrArg Prod.snd (hactual n)
  have hrn : Tendsto (fun n => |r n|) atTop (𝓝 0) := by simpa using hr.abs
  have hRead : Tendsto (fun n => ‖a (Y n)‖) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs,hm,abs_mul,hσ,one_mul] using hrn
  refine ⟨tendsto_zero_iff_norm_tendsto_zero.mpr hRead,?_⟩
  have hTerm : Continuous (terminal η) := by unfold terminal ray; fun_prop
  have hDrift : Tendsto (fun n => (sideScale η*r n) • planeH b (x n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hh : Tendsto (fun n => (|sideScale η| * |r n|) * C) atTop (𝓝 0) := by
      simpa only [mul_zero,zero_mul] using (hrn.const_mul |sideScale η|).mul_const C
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hh
    rw [norm_smul,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hx n) (by positivity)
  have h := ((hTerm.continuousAt.tendsto.comp hs).add hDrift)
  simpa only [hu,Function.comp_apply,add_zero] using h

theorem chart_physical_limit {η : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
    {r s σ : ℕ → ℝ} {x : ℕ → Plane} {S : State} {slim C : ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hrp : ∀ n, 0 < r n)
    (hs : Tendsto s atTop (𝓝 slim)) (hσ : ∀ n, |σ n| = 1)
    (hx : ∀ n, ‖planeH b (x n)‖ ≤ C)
    (hactual : ∀ n, unpack (Z η n S) = signedRow η b (σ n) (r n,s n,x n)) :
    Tendsto (fun n => a (Z η n S)) atTop (𝓝 0) ∧
      Tendsto (fun n => u (Z η n S)) atTop (𝓝 (terminal η slim)) :=
  chart_physical_limit_of_rows hr hrp hs hσ hx hactual

#print axioms chart_geometric_limit
#print axioms chart_physical_limit_of_rows
#print axioms chart_physical_limit


end MAIS.CoinLine.ParityChart
