module

public import O5QuadraticBound
public import O5QuadraticAllPatterns
public import O5TerminalTransfer
public import O5OffProbability

@[expose] public section

open MAIS.SelectionRadial MAIS.SelectionNonzeroLimit MAIS.SelectionSupport
open MAIS.Decay Filter Set MeasureTheory
open scoped Topology NNReal ENNReal
namespace MAIS.O5Regular
noncomputable section
variable {G I : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]

omit [Group G] [DecidableEq G] [DecidableEq I] in
theorem quadraticCentered_smul (s : ℝ) (p : Params I G) :
    quadraticCentered (s • p) = s^3 • quadraticCentered p := by
  have h (a b c : G) : quadraticLogits (s • p) a b c = s^3 * quadraticLogits p a b c := by
    simp only [quadraticLogits,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [smul_eq_mul]
    ring
  funext a b c
  simp only [quadraticCentered,Decay.center,mean,h, Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,mul_div_assoc]
  ring

omit [Group G] [DecidableEq G] [DecidableEq I] in
theorem continuous_quadraticCentered : Continuous (quadraticCentered (I:=I) (G:=G)) := by
  unfold quadraticCentered quadraticLogits Decay.center mean
  fun_prop

theorem small_actual_profile {rate r : ℝ} (hrate : 0 < rate) (hr : 0 < r)
    {p : ℝ → Params I G} (hp : QuadraticPath rate p) (hi : ‖p 0‖ ≤ r)
    (hsmall : 4*(24*(Fintype.card I:ℝ))*r < 2*rate) :
    ∃ Z : Params I G,
      Tendsto (fun t => Real.exp ((2*rate)*t) • p t) atTop (𝓝 Z) ∧
      ‖Z-p 0‖ ≤ 4*(24*(Fintype.card I:ℝ))*r^2/(2*rate) := by
  let a := 2*rate
  let K := 24*(Fintype.card I:ℝ)
  let Y := fun t : ℝ => Real.exp (a*t) • p t
  let V := fun t : ℝ => -(Real.exp (a*t) • quadraticR (p t))
  have ha : 0 < a := by dsimp [a]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have he (t : ℝ) : Real.exp (-a*t) * Real.exp (a*t) = 1 := by
    rw [← Real.exp_add,show -a*t + a*t = 0 by ring,Real.exp_zero]
  have hY : ContinuousOn Y (Ici 0) :=
    (by fun_prop : Continuous (fun t : ℝ => Real.exp (a*t))).continuousOn.smul hp.1
  have hV : ContinuousOn V (Ici 0) :=
    ((by fun_prop : Continuous (fun t : ℝ => Real.exp (a*t))).continuousOn.smul
      (continuous_quadraticR.continuousOn.comp hp.1 (Set.mapsTo_univ _ _))).neg
  have hd (t : ℝ) (ht : t > 0) : HasDerivAt Y (V t) t := by
    have hE : HasDerivAt (fun u : ℝ => Real.exp (a*u)) (Real.exp (a*t)*a) t := by
      simpa [Function.comp_def] using ((Real.hasDerivAt_exp (a*t)).comp t ((hasDerivAt_id t).const_mul a))
    convert hE.smul (quadratic_path_deriv hp ht) using 1
    simp [a,V,smul_smul,smul_add,smul_neg]
  have hb (t : ℝ) : ‖V t‖ ≤ K * ‖Y t‖^2 * Real.exp (-a*t) := by
    have hEq : p t = Real.exp (-a*t) • Y t := by
      change p t = Real.exp (-a*t) • (Real.exp (a*t) • p t)
      rw [smul_smul,he,one_smul]
    simp only [V,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le]
    calc
      _ ≤ Real.exp (a*t) * (K*‖p t‖^2) :=
        mul_le_mul_of_nonneg_left (quadraticR_bound _) (Real.exp_pos _).le
      _ = _ := by
        nth_rw 1 [hEq]
        simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le]
        calc
          _ = (Real.exp (-a*t)*Real.exp (a*t)) * (K * ‖Y t‖^2 * Real.exp (-a*t)) := by ring
          _ = _ := by rw [he,one_mul]
  have hi' : ‖Y 0‖ ≤ r := by simpa [Y] using hi
  simpa [Y,a,K] using (MAIS.O5SmallFlow.small_profile ha hK hr hsmall hY hV hd hi'
    (fun t _ _ => hb t)).2

def quadraticWeight (p : Params I G) (k : Key G) : ℝ :=
  spectralWeight (labelOf G) (Subtype.val : Species G → G → ℂ) (quadraticCentered p) k

omit [DecidableEq I] in
theorem quadraticWeight_scale {s : ℝ} (hs : 0 < s) (p : Params I G) (k : Key G) :
    quadraticWeight (s • p) k = quadraticWeight p k := by
  unfold quadraticWeight
  rw [quadraticCentered_smul,positive_scale_invariant (pow_pos hs 3)]

omit [DecidableEq I] in
theorem quadraticWeight_continuousAt {p : Params I G} (hp : quadraticCentered p ≠ 0) (k : Key G) :
    ContinuousAt (fun q : Params I G => quadraticWeight q k) p :=
  (continuousAt_spectralWeight (labelOf G) Subtype.val k hp).comp
    continuous_quadraticCentered.continuousAt

omit [DecidableEq I] in
theorem measurable_quadraticWeight (k : Key G) :
    Measurable (fun p : Params I G => quadraticWeight p k) := by
  have h (j : Species G) :
      Measurable (fun p : Params I G => ‖characterPairing (quadraticCentered p) j.val‖ /
        logitNorm (quadraticCentered p)) :=
    ((continuous_characterPairing j.val).comp continuous_quadraticCentered).norm.measurable.div
      ((continuous_logitNorm (G:=G)).comp continuous_quadraticCentered).measurable
  unfold quadraticWeight spectralWeight classWeight
  exact (Finset.measurable_fun_sum _ fun j _ => (h j).pow_const 2).sqrt

/-- A strict static pattern has an actual nonempty open ball of physical
initial values whose complete smooth paths have that terminal pattern. -/
theorem quadratic_reachability [Nontrivial G] [Nonempty I] (S : Finset (Key G))
    {ε rate : ℝ} (hε : 0 < ε) (hcut : ε < quadraticCutoff G) (hrate : 0 < rate) :
    ∃ (z₀ : Params I G) (δ : ℝ), 0 < δ ∧
      ∀ p : ℝ → Params I G, p 0 ∈ Metric.ball z₀ δ → QuadraticPath rate p →
        ∃ B : Key G → ℝ,
          (∀ k, Tendsto (fun t => quadraticWeight (p t) k) atTop (𝓝 (B k))) ∧
          (∀ k ∈ S, ε < B k) ∧ ∀ k ∉ S, B k < ε := by
  obtain ⟨w,hw,hP,hN⟩ := quadratic_strict_witnesses (I:=I) S hε hcut
  have hlocal : ∀ᶠ z : Params I G in 𝓝 w,
      quadraticCentered z ≠ 0 ∧ ∀ k : Key G,
        if k ∈ S then ε < quadraticWeight z k else quadraticWeight z k < ε := by
    have hnz : ∀ᶠ z : Params I G in 𝓝 w, quadraticCentered z ≠ 0 :=
      continuous_quadraticCentered.continuousAt.preimage_mem_nhds
        (isClosed_singleton.isOpen_compl.mem_nhds (by exact hw))
    refine hnz.and (eventually_all.2 (fun k => ?_))
    by_cases h : k ∈ S
    · simp only [h,if_true]
      exact (quadraticWeight_continuousAt hw k).eventually (lt_mem_nhds (hP k h))
    · simp only [h,if_false]
      exact (quadraticWeight_continuousAt hw k).eventually (gt_mem_nhds (hN k h))
  obtain ⟨b,hb,hball⟩ := Metric.eventually_nhds_iff.mp hlocal
  let η := min 1 (b/2)
  let D := ‖w‖+1
  let K := 24*(Fintype.card I:ℝ)
  have hη : 0 < η := lt_min (by norm_num) (by linarith)
  have hD : 0 < D := by dsimp [D]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hK' : 0 < K+1 := by linarith
  obtain ⟨s,hs,hsb⟩ := exists_between (show 0 <
    min (2*rate/(4*(K+1)*D)) (b*(2*rate)/(8*(K+1)*D^2)) by positivity)
  have hs₁ := hsb.trans_le (min_le_left _ _)
  have hs₂ := hsb.trans_le (min_le_right _ _)
  let r := s*D
  have hr : 0 < r := mul_pos hs hD
  have hsmall : 4*K*r < 2*rate := by
    have h := (lt_div_iff₀ (by positivity : 0 < 4*(K+1)*D)).1 hs₁
    dsimp [r]
    nlinarith only [h, mul_pos hs hD]
  refine ⟨s • w, s*η, mul_pos hs hη,fun p hp hp' => ?_⟩
  rw [Metric.mem_ball,dist_eq_norm] at hp
  have h₀ : ‖p 0‖ ≤ r := by
    have h := norm_add_le (p 0-s • w) (s • w)
    rw [sub_add_cancel,norm_smul,Real.norm_eq_abs,abs_of_pos hs] at h
    have he := mul_le_mul_of_nonneg_left (min_le_left 1 (b/2)) hs.le
    dsimp [r,D]
    linarith
  obtain ⟨Z,hZ,hE⟩ := small_actual_profile hrate hr hp' h₀ hsmall
  have he : 4*K*r^2/(2*rate) < s*(b/2) := by
    have h := (lt_div_iff₀ (by positivity : 0 < 8*(K+1)*D^2)).1 hs₂
    apply (div_lt_iff₀ (by positivity : 0 < 2*rate)).2
    dsimp [r]
    nlinarith only [mul_lt_mul_of_pos_right h hs,mul_pos hs (mul_pos hs (sq_pos_of_pos hD))]
  have hE' : ‖Z-p 0‖ < s*(b/2) := hE.trans_lt he
  have hδ : ‖s⁻¹ • Z - w‖ < b := by
    have htri := norm_add_le (Z-p 0) (p 0-s • w)
    rw [sub_add_sub_cancel] at htri
    have hW : s⁻¹ • Z - w = s⁻¹ • (Z - s • w) := by
      rw [smul_sub,smul_smul,inv_mul_cancel₀ hs.ne',one_smul]
    rw [hW,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)]
    have hsη := mul_le_mul_of_nonneg_left (min_le_right 1 (b/2)) hs.le
    have hf : ‖Z-s • w‖ < s*b := by linarith
    simpa only [← mul_assoc,inv_mul_cancel₀ hs.ne',one_mul] using
      mul_lt_mul_of_pos_left hf (inv_pos.mpr hs)
  have hZpattern := hball (by simpa only [dist_eq_norm] using hδ)
  have hL : Tendsto (fun t => s⁻¹ • (Real.exp ((2*rate)*t) • p t)) atTop (𝓝 (s⁻¹ • Z)) :=
    hZ.const_smul s⁻¹
  refine ⟨fun k => quadraticWeight (s⁻¹ • Z) k,fun k => ?_,fun k hk => ?_,fun k hk => ?_⟩
  · refine ((quadraticWeight_continuousAt hZpattern.1 k).tendsto.comp hL).congr ?_
    intro t
    simp only [Function.comp_apply,quadraticWeight_scale (inv_pos.mpr hs),quadraticWeight_scale (Real.exp_pos _)]
  · simpa [hk] using hZpattern.2 k
  · simpa [hk] using hZpattern.2 k

/-- The Gaussian seeds reaching a prescribed strict terminal pattern have
positive probability; global existence of limits is a separate assertion. -/
theorem quadratic_gaussian_reachability [Nontrivial G] [Nonempty I] (S : Finset (Key G))
    {ε rate : ℝ} (hε : 0 < ε) (hcut : ε < quadraticCutoff G) (hrate : 0 < rate)
    {τ : ℝ≥0} (hτ : 0 < τ) (p : MAIS.SelectionAllOff.Seed I G → ℝ → Params I G)
    (hp : ∀ x, p x 0 = MAIS.SelectionAllOff.init x)
    (hpath : ∀ x, QuadraticPath rate (p x)) :
    ∃ U : Set (MAIS.SelectionAllOff.Seed I G), IsOpen U ∧
      0 < MAIS.SelectionAllOff.law τ U ∧
      ∀ x ∈ U, ∃ B : Key G → ℝ,
        (∀ k, Tendsto (fun t => quadraticWeight (p x t) k) atTop (𝓝 (B k))) ∧
        (∀ k ∈ S, ε < B k) ∧ ∀ k ∉ S, B k < ε := by
  obtain ⟨z,δ,hδ,h⟩ := quadratic_reachability (I:=I) S hε hcut hrate
  let U := (MAIS.SelectionAllOff.init : MAIS.SelectionAllOff.Seed I G → Params I G) ⁻¹'
    Metric.ball z δ
  have hcont : Continuous (MAIS.SelectionAllOff.init : MAIS.SelectionAllOff.Seed I G → Params I G) := by
    unfold MAIS.SelectionAllOff.init
    fun_prop
  have hU : IsOpen U := Metric.isOpen_ball.preimage hcont
  let x₀ : MAIS.SelectionAllOff.Seed I G := fun j =>
    if j.1 = 0 then z.1 j.2.1 j.2.2 else if j.1 = 1 then z.2.1 j.2.1 j.2.2
      else z.2.2 j.2.1 j.2.2
  have he : MAIS.SelectionAllOff.init x₀ = z := by
    rcases z with ⟨u,v,w⟩
    simp [MAIS.SelectionAllOff.init,x₀]
  have hu : x₀ ∈ U := by change MAIS.SelectionAllOff.init x₀ ∈ Metric.ball z δ; rw [he]
                         exact Metric.mem_ball_self hδ
  refine ⟨U,hU,MAIS.SelectionGaussianSupport.iidGaussian_open_pos hτ hU ⟨x₀,hu⟩,fun x hx => ?_⟩
  refine h (p x) ?_ (hpath x)
  rw [hp]
  exact hx

/-- Every target key set has positive mass under any existing limiting
weight law for the physical complete measurable selection. -/
theorem quadratic_full_support_of_limits [Nontrivial G] [Nonempty I]
    {ε rate : ℝ} (hε : 0 < ε) (hcut : ε < quadraticCutoff G) (hrate : 0 < rate)
    {τ : ℝ≥0} (hτ : 0 < τ) (p : MAIS.SelectionAllOff.Seed I G → ℝ → Params I G)
    (hp : ∀ x, p x 0 = MAIS.SelectionAllOff.init x)
    (hpath : ∀ x, QuadraticPath rate (p x))
    (hmeas : ∀ t, Measurable (fun x => p x t))
    {B : MAIS.SelectionAllOff.Seed I G → Key G → ℝ}
    (hB : ∀ x k, Tendsto (fun t => quadraticWeight (p x t) k) atTop (𝓝 (B x k)))
    (S : Set (Key G)) :
    0 < MAIS.SelectionLaw.law (MAIS.SelectionAllOff.law τ) ε B {S} := by
  classical
  obtain ⟨U,hU,hP,h⟩ := quadratic_gaussian_reachability S.toFinset hε hcut hrate hτ p hp hpath
  have hM := MAIS.SelectionLaw.measurable_limit
    (fun t k => (measurable_quadraticWeight (I:=I) k).comp (hmeas t)) hB
  rw [MAIS.SelectionLaw.law,Measure.map_apply
    (MAIS.SelectionLaw.measurable_keySet ε hM) (measurableSet_singleton S)]
  refine hP.trans_le (measure_mono (fun x hx => ?_))
  obtain ⟨b,hb,hp,hn⟩ := h x hx
  have he (k : Key G) : B x k = b k := tendsto_nhds_unique (hB x k) (hb k)
  change MAIS.SelectionLaw.keySet ε B x ∈ ({S} : Set (Set (Key G)))
  apply Set.mem_singleton_iff.mpr
  ext k
  change ε ≤ B x k ↔ k ∈ S
  rw [he]
  by_cases hk : k ∈ S
  · exact iff_of_true ((hp k (by simpa)).le) hk
  · exact iff_of_false (not_le_of_gt (hn k (by simpa))) hk

end
end MAIS.O5Regular
#print axioms MAIS.O5Regular.small_actual_profile
#print axioms MAIS.O5Regular.quadratic_reachability
#print axioms MAIS.O5Regular.quadratic_gaussian_reachability
#print axioms MAIS.O5Regular.quadratic_full_support_of_limits
