module

public import O5QuadraticRadialBound
public import O5QuadraticCriticalLimit

@[expose] public section

/-! A genuine no-Łojasiewicz global parameter-convergence branch:
the explicit large-decay regime has no other cluster equilibria and
its small ball traps a late point of every trajectory. -/
open MAIS.SelectionRadial MAIS.SelectionEnergy Filter Set MeasureTheory
open scoped Topology
namespace MAIS.O5Regular
noncomputable section
variable {G I : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]

theorem quadratic_critical_cluster {rate : ℝ} (hr : 0 < rate)
    {p : ℝ → Params I G} (hp : QuadraticPath rate p) :
    ∃ (t : ℕ → ℝ) (q : Params I G),
      (∀ n, 0 ≤ t n) ∧ Tendsto t atTop atTop ∧ Tendsto (p ∘ t) atTop (𝓝 q) ∧ QuadraticCritical rate q := by
  let E := fun t : ℝ => quadraticObjective rate (p t)
  have hEc : ContinuousOn E (Ici 0) :=
    (continuous_quadraticObjective rate).continuousOn.comp hp.1 (mapsTo_univ _ _)
  have hE (n : ℕ) : ∃ t ∈ Ioo (n:ℝ) ((n:ℝ)+1),
      normSq (qVelocity rate (p t)) = E n - E ((n:ℝ)+1) := by
    have hn : (n:ℝ) < (n:ℝ)+1 := by linarith
    have hnc : ContinuousOn E (Icc (n:ℝ) ((n:ℝ)+1)) :=
      hEc.mono (fun t ht => (Nat.cast_nonneg n).trans ht.1)
    have hnd : DifferentiableOn ℝ E (Ioo (n:ℝ) ((n:ℝ)+1)) :=
      fun t ht => (quadratic_energy_deriv hp ((Nat.cast_nonneg n).trans_lt ht.1)).differentiableAt.differentiableWithinAt
    obtain ⟨s,hs,h⟩ := exists_deriv_eq_slope E hn hnc hnd
    rw [(quadratic_energy_deriv hp ((Nat.cast_nonneg n).trans_lt hs.1)).deriv,
      add_sub_cancel_left,div_one] at h
    exact ⟨s,hs,by linarith⟩
  choose t ht hSpeed using hE
  have htTop : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun n => (ht n).1.le) tendsto_natCast_atTop_atTop
  have htPos (n : ℕ) : 0 < t n := (Nat.cast_nonneg n).trans_lt (ht n).1
  let e := fun n : ℕ => E n
  have hea : Antitone e := fun m n hmn => quadratic_energy_antitone hp
    (show (m:ℝ) ∈ Ici 0 from mem_Ici.mpr (Nat.cast_nonneg m))
    (show (n:ℝ) ∈ Ici 0 from mem_Ici.mpr (Nat.cast_nonneg n)) (Nat.cast_le.mpr hmn)
  have heb : BddBelow (range e) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact (mul_nonneg hr.le (normSq_nonneg _)).trans (quadraticObjective_coercive _ _)
  have hET := tendsto_atTop_ciInf hea heb
  have hSpe : Tendsto (fun n : ℕ => normSq (qVelocity rate (p (t n)))) atTop (𝓝 0) := by
    have hh := hET.sub (hET.comp (tendsto_add_atTop_nat 1))
    simpa [e,hSpeed,Nat.cast_succ] using hh
  have hVel : Tendsto (fun n : ℕ => qVelocity rate (p (t n))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq : Tendsto (fun n : ℕ => ‖qVelocity rate (p (t n))‖^2) atTop (𝓝 0) :=
      squeeze_zero (fun _ => sq_nonneg _) (fun _ => norm_sq_le_normSq _) hSpe
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hs
  let R := Real.sqrt (quadraticObjective rate (p 0)/rate)
  have hB (n : ℕ) : p (t n) ∈ Metric.closedBall 0 R := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact Real.le_sqrt_of_sq_le (quadratic_bounded hr hp (t n) (htPos n).le)
  obtain ⟨q,hq,j,hj,hLim⟩ := (isCompact_closedBall (0 : Params I G) R).tendsto_subseq (x := p ∘ t) hB
  have hjTop := hj.tendsto_atTop
  refine ⟨t ∘ j,q,fun n => (htPos _).le,htTop.comp hjTop,by simpa [Function.comp_assoc] using hLim,?_⟩
  intro d
  have hD := ((continuous_qDirection rate d).tendsto q).comp hLim
  have hNV : Tendsto (fun n => -qVelocity rate (p (t (j n)))) atTop (𝓝 0) := by
    simpa only [neg_zero,Function.comp_def] using (hVel.comp hjTop).neg
  have hN := ((continuous_euclideanDirection d).tendsto (0 : Params I G)).comp hNV
  have hn0 : euclideanCovector (0 : Params I G) d=0 := by simp [euclideanCovector]
  rw [hn0] at hN
  have hEq (n : ℕ) :
      qDirection rate (p (t (j n))) d =
        euclideanCovector (-(qVelocity rate (p (t (j n))))) d := by
    obtain ⟨v,hv,hg⟩ := hp.2 (t (j n)) (htPos (j n))
    have he : v = qVelocity rate (p (t (j n))) := hv.unique (quadratic_path_deriv hp (htPos (j n)))
    rw [← he]
    exact (hasDerivAt_quadraticObjective rate _ _).unique (hg d)
  have h0 : qDirection rate q d = 0 := tendsto_nhds_unique (hD.congr hEq) hN
  have hQ : HasDerivAt (fun s : ℝ => quadraticObjective rate (q+s • d)) (qDirection rate q d) 0 :=
    hasDerivAt_quadraticObjective rate q d
  rwa [h0] at hQ

/-- The explicit no-other-critical-point test gives unconditional
parameter convergence to zero on every complete quadratic flow. -/
theorem quadratic_parameter_limit_large_decay {rate : ℝ} (hr : 0 < rate)
    (hLarge : 3*(24*(Fintype.card I:ℝ))^2*Real.log (Fintype.card G) < 8*rate^3)
    {p : ℝ → Params I G} (hp : QuadraticPath rate p) :
    Tendsto p atTop (𝓝 0) := by
  obtain ⟨t,q,ht,_,hlim,hcrit⟩ := quadratic_critical_cluster hr hp
  rw [no_nonzero_quadratic_critical_of_large_decay hr hLarge hcrit] at hlim
  let K := 24*(Fintype.card I:ℝ)
  let r := 2*rate/(8*(K+1))
  have hr' : 0 < r := by dsimp [r,K]; positivity
  have hsmall : 4*K*r < 2*rate := by
    have hK : 0 ≤ K := by dsimp [K]; positivity
    dsimp only [r]
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity : 0 < 8*(K+1))]
    nlinarith only [hK,hr,mul_nonneg hK hr.le]
  have hrB := hlim.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr'))
  obtain ⟨n,hn⟩ := hrB.exists
  let T := t n
  let w := fun s : ℝ => p (s+T)
  have hw : QuadraticPath rate w := by
    refine ⟨hp.1.comp (by fun_prop) (fun s hs => add_nonneg hs (ht n)),fun s hs => ?_⟩
    obtain ⟨v,hv,hg⟩ := hp.2 (s+T) (add_pos_of_pos_of_nonneg hs (ht n))
    refine ⟨v,?_,fun d => hg d⟩
    simpa [w,Function.comp_def] using hv.scomp s ((hasDerivAt_id s).add_const T)
  have hw0 : ‖w 0‖ ≤ r := by
    rw [dist_zero_right] at hn
    simpa [w,T,Function.comp_def] using hn.le
  obtain ⟨Z,hZ,_⟩ := small_actual_profile hr hr' hw hw0 hsmall
  have hW : Tendsto w atTop (𝓝 0) := by
    have h := (MAIS.O5SmallFlow.exp_neg_tendsto (show 0 < 2*rate by positivity)).smul hZ
    rw [zero_smul] at h
    refine h.congr fun s => ?_
    rw [smul_smul,← Real.exp_add]
    have he : -(2*rate)*s+(2*rate)*s=0 := by ring
    rw [he,Real.exp_zero,one_smul]
  have hT : Tendsto (fun t : ℝ => t-T) atTop atTop :=
    tendsto_atTop.mpr fun b => (eventually_ge_atTop (b+T)).mono fun t ht => le_sub_iff_add_le.mpr ht
  simpa [Function.comp_def,w] using hW.comp hT

end
end MAIS.O5Regular
#print axioms MAIS.O5Regular.quadratic_critical_cluster
#print axioms MAIS.O5Regular.quadratic_parameter_limit_large_decay
