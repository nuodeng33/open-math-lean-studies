import MAISDecayInactive
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! A direct finite-selection chain rule. No definability hypothesis or
unchanged chamber assumption is needed on the time trajectory. -/
namespace MAIS.Decay
noncomputable section
open Filter Topology Set MeasureTheory

variable {W I : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [Finite I]

structure Charts (f : W → ℝ) (F : I → W → ℝ) : Prop where
  cont : Continuous f
  smooth : ∀ i, ContDiff ℝ 1 (F i)
  cover : ∀ z, ∃ i, f z = F i z

variable {f : W → ℝ} {F : I → W → ℝ}

private theorem Charts.direction (hf : Charts f F) {z : W} {p : W →L[ℝ] ℝ}
    (hp : HasFDerivAt f p z) (v : W) :
    ∃ i, f z = F i z ∧ p v = fderiv ℝ (F i) z v := by
  let w := fun t : ℝ => z + t • v
  have hw : HasDerivAt w v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z)
  have hw0 : w 0 = z := by simp [w]
  have hi : ∃ i, ∃ᶠ t in 𝓝[≠] (0:ℝ), f (w t) = F i (w t) := by
    by_contra! h
    have ha : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ i, f (w t) ≠ F i (w t) :=
      eventually_all.mpr fun i => not_frequently.mp (h i)
    obtain ⟨t,ht⟩ := ha.exists
    exact (hf.cover (w t)).elim fun i he => ht i he
  obtain ⟨i,hi⟩ := hi
  have he : (f ∘ w) 0 = (F i ∘ w) 0 := tendsto_nhds_unique_of_frequently_eq
    (hf.cont.continuousAt.tendsto.comp (hw.continuousAt.continuousWithinAt))
    ((hf.smooth i).continuous.continuousAt.tendsto.comp hw.continuousAt.continuousWithinAt) hi
  rw [← hw0] at hp ⊢
  refine ⟨i, he, ?_⟩
  have A := hp.comp_hasDerivAt _ hw
  have B := (((hf.smooth i).differentiable le_rfl) (w 0)).hasFDerivAt.comp_hasDerivAt _ hw
  apply tendsto_nhds_unique_of_frequently_eq (hasDerivAt_iff_tendsto_slope.mp A)
    (hasDerivAt_iff_tendsto_slope.mp B)
  exact hi.mono fun t ht => by simp only [slope,he,Function.comp_apply,ht]

/-- At a point where all active charts give the same answer in direction v,
the *full* physical Clarke hull gives exactly that answer. -/
theorem Charts.clarke (hf : Charts f F) {z v : W} {a : ℝ}
    (ha : ∀ i, f z = F i z → fderiv ℝ (F i) z v = a)
    {p : W →L[ℝ] ℝ} (hp : p ∈ clarkeHull f z) : p v = a := by
  let G (i : I) := {y : W × (W →L[ℝ] ℝ) | f y.1 = F i y.1 ∧
    y.2 v = fderiv ℝ (F i) y.1 v}
  have hc (i : I) : IsClosed (G i) :=
    (isClosed_eq (hf.cont.comp continuous_fst) ((hf.smooth i).continuous.comp continuous_fst)).inter
      (isClosed_eq (continuous_snd.clm_apply continuous_const)
      ((((hf.smooth i).continuous_fderiv le_rfl).comp continuous_fst).clm_apply continuous_const))
  have hg : closure {y : W × (W →L[ℝ] ℝ) | HasFDerivAt f y.2 y.1} ⊆ ⋃ i, G i :=
    closure_minimal (fun _ hy => mem_iUnion.mpr (hf.direction hy v)) (isClosed_iUnion_of_finite hc)
  have hh : clarkeHull f z ⊆ {q : W →L[ℝ] ℝ | q v = a} := by
    apply closure_minimal _ (isClosed_eq (continuous_id.clm_apply continuous_const) continuous_const)
    apply convexHull_min _ (convex_hyperplane (ContinuousLinearMap.apply ℝ ℝ v).isLinear a)
    intro q hq
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hg (show (z,q) ∈ _ from hq))
    exact hi.2.trans (ha i hi.1)
  exact hh hp

private theorem recurrent_times (s : Set ℝ) :
    ∀ᵐ t : ℝ, t ∈ s → ∃ᶠ u in 𝓝[≠] t, u ∈ s := by
  have h : ∀ᵐ t : ℝ, ¬(t ∈ s ∧ 𝓝[s ∩ Ioi t] t = ⊥) := by
    simpa only [ae_iff,not_not] using (countable_setOf_isolated_right_within (s:=s)).measure_zero volume
  filter_upwards [h] with t ht hs
  haveI : NeBot (𝓝[s ∩ Ioi t] t) := ⟨fun h0 => ht ⟨hs,h0⟩⟩
  intro hn
  have hle : 𝓝[s ∩ Ioi t] t ≤ 𝓝[≠] t :=
    nhdsWithin_mono _ (fun _ hu => ne_of_gt hu.2)
  have hh : ∀ᶠ u in 𝓝[s ∩ Ioi t] t, u ∈ s ∩ Ioi t := self_mem_nhdsWithin
  obtain ⟨u,hu,hnu⟩ := (hh.and (Eventually.filter_mono hle hn)).exists
  exact hnu hu.1

/-- For almost all times when the input has a derivative, the output
derivative is the evaluation of *every* Clarke differential on that velocity. -/
theorem Charts.chain (hf : Charts f F) (x : ℝ → W) :
    ∀ᵐ t : ℝ, ∀ v : W, HasDerivAt x v t → ∀ p ∈ clarkeHull f (x t),
      HasDerivAt (f ∘ x) (p v) t := by
  have hh := ae_all_iff.mpr fun i : I => ae_all_iff.mpr fun j : I =>
    recurrent_times {t | F i (x t) = F j (x t)}
  filter_upwards [hh] with t ht v hv p hp
  obtain ⟨i,hi⟩ := hf.cover (x t)
  have hd (j) := (((hf.smooth j).differentiable le_rfl) (x t)).hasFDerivAt.comp_hasDerivAt t hv
  have hmatch (j) (hj : f (x t) = F j (x t)) :
      fderiv ℝ (F j) (x t) v = fderiv ℝ (F i) (x t) v := by
    have he : F j (x t) = F i (x t) := hj.symm.trans hi
    apply tendsto_nhds_unique_of_frequently_eq (hasDerivAt_iff_tendsto_slope.mp (hd j))
      (hasDerivAt_iff_tendsto_slope.mp (hd i))
    exact (ht j i he).mono fun u hu => by
      change F j (x u) = F i (x u) at hu
      simp only [slope,Function.comp_apply,he,hu]
  rw [hf.clarke hmatch hp,hasDerivAt_iff_tendsto_slope]
  intro S hS
  have he : ∀ᶠ u in 𝓝[≠] t, ∀ j, f (x u) = F j (x u) → slope (f ∘ x) t u ∈ S := by
    apply eventually_all.mpr
    intro j
    by_cases hj : f (x t) = F j (x t)
    · have hd' := hasDerivAt_iff_tendsto_slope.mp (hd j)
      rw [hmatch j hj] at hd'
      filter_upwards [hd' hS] with u hu h1
      change slope (F j ∘ x) t u ∈ S at hu
      simpa only [slope, Function.comp_apply, hj, h1] using hu
    · have hne := ((hf.cont.continuousAt.comp hv.continuousAt).sub
        ((hf.smooth j).continuous.continuousAt.comp hv.continuousAt)).eventually_ne (sub_ne_zero.mpr hj)
      filter_upwards [hne.filter_mono nhdsWithin_le_nhds] with u hu h1
      exact False.elim (hu (sub_eq_zero.mpr h1))
  change ∀ᶠ u in 𝓝[≠] t, slope (f ∘ x) t u ∈ S
  filter_upwards [he] with u hu
  obtain ⟨j,hj⟩ := hf.cover (x u)
  exact hu j hj

theorem IntegralCurve.deriv_ae {x v : ℝ → ℝ} (h : IntegralCurve x v)
    {b : ℝ} (hb : 0 ≤ b) : ∀ᵐ t : ℝ, t ∈ Ioo 0 b → HasDerivAt x (v t) t := by
  have ha := ((intervalIntegrable_iff_integrableOn_Icc_of_le hb).mpr (h.int b hb)).ae_hasDerivAt_integral
  rw [uIcc_of_le hb] at ha
  filter_upwards [ha] with t ht hu
  apply ((ht ⟨hu.1.le,hu.2.le⟩ 0 ⟨le_rfl,hb⟩).add_const (x 0)).congr_of_eventuallyEq
  filter_upwards [Ici_mem_nhds hu.1] with u hv
  rw [intervalIntegral.integral_of_le (show 0 ≤ u from hv)]
  exact sub_eq_iff_eq_add.mp (h.inc _ _ le_rfl hv)

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι]
variable {r : ℝ} {x v : ℝ → Weights ι G}

theorem IsClarkeFlow.deriv_ae (h : IsClarkeFlow r x v)
    {b : ℝ} (hb : 0 ≤ b) : ∀ᵐ t : ℝ, t ∈ Ioo 0 b → HasDerivAt x (v t) t := by
  have hu := ae_all_iff.mpr fun i => ae_all_iff.mpr fun a => (h.u i a).deriv_ae hb
  have hw := ae_all_iff.mpr fun i => ae_all_iff.mpr fun a => (h.w i a).deriv_ae hb
  have hz := ae_all_iff.mpr fun i => ae_all_iff.mpr fun a => (h.z i a).deriv_ae hb
  filter_upwards [hu,hw,hz] with t ht ht' ht'' hs
  rw [hasDerivAt_iff_tendsto_slope]
  exact (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun a =>
    hasDerivAt_iff_tendsto_slope.mp (ht i a hs)).prodMk_nhds
    ((tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun a =>
      hasDerivAt_iff_tendsto_slope.mp (ht' i a hs)).prodMk_nhds
      (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun a =>
      hasDerivAt_iff_tendsto_slope.mp (ht'' i a hs)))

abbrev BitGate (ι G : Type*) := ι → G → G → Bool

def chartEnergy (r : ℝ) (m : BitGate ι G) : Weights ι G → ℝ :=
  maskedEnergy (fun i a b => if m i a b then 1 else 0) r

open private MAIS.Decay.continuous_decayObjective from MAISDecayObjective

theorem energy_charts (r : ℝ) :
    Charts (energy (ι:=ι) (G:=G) r) (chartEnergy r) := by
  refine ⟨MAIS.Decay.continuous_decayObjective r,fun m => masked_smooth _ r, fun z => ?_⟩
  let m := fun i a b => decide (0 < z.1 i a + z.2.1 i b)
  refine ⟨m,?_⟩
  have he : networkLogits z.1 z.2.1 z.2.2 =
      maskedLogit (fun i a b => if m i a b then 1 else 0) z := by
    funext a b c
    unfold networkLogits maskedLogit
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : 0 < z.1 i a + z.2.1 i b
    · simp [m,h,max_eq_right h.le,mul_comm]
    · simp [m,h,max_eq_left (not_lt.mp h)]
  unfold energy decayObjective networkCrossEntropy
  rw [he]
  rfl

/-- Full energy dissipation identity along any integral Clarke flow,
including time sets spent in nontrivial intersections of gate faces. -/
theorem IsClarkeFlow.energy_ae (h : IsClarkeFlow r x v) {b : ℝ} (hb : 0 ≤ b) :
    ∀ᵐ t : ℝ, t ∈ Ioo 0 b → HasDerivAt (fun s => energy r (x s)) (-sizeSq (v t)) t := by
  have ha := (ae_restrict_iff' measurableSet_Ici).mp h.inclusion
  filter_upwards [ha, (energy_charts r).chain x, h.deriv_ae hb] with t ht hc hd hu
  obtain ⟨p,hp,he⟩ := ht hu.1.le
  have hh := hc (v t) (hd hu) p hp
  rw [he,parameterPair_self] at hh
  exact hh

#print axioms Charts.clarke
#print axioms Charts.chain
#print axioms IsClarkeFlow.deriv_ae
#print axioms IsClarkeFlow.energy_ae
end
end MAIS.Decay
