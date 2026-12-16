import Batteries.Tactic.OpenPrivate
import O5ReluResonantProjectedQuartic
import O5ReluResonantDissipation

/-! The corrected slow energy of the original resonant ReLU path has
a genuine limit, strictly below its value at every finite tail time. -/
open Filter MeasureTheory Set InnerProductSpace
open scoped Topology Interval NNReal
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFaceOperator MAIS.SelectionEnergy
open MAIS.SelectionNormalizedFlow MAIS.SelectionExponentialEnvelope
open private MAIS.O5ExponentialAngular.antitone_tail_limit from O5ExponentialRayleighLimit

namespace MAIS.O5ExponentialAngular
noncomputable section
variable {I G : Type} [Group G] [Fintype G] [Fintype I]

private theorem locallyLipschitzOn_combine_scalar {f g : ℝ → ℝ} {T : ℝ}
    (B : ℝ) (hf : LocallyLipschitzOn (Ici T) f) (hg : LocallyLipschitzOn (Ici T) g) :
    LocallyLipschitzOn (Ici T) (fun t => f t+B*g t) := by
  intro t ht
  obtain ⟨L,V,hV,hLipV⟩ := hf ht
  obtain ⟨K,W,hW,hLipW⟩ := hg ht
  let C := ‖B‖₊
  have hB : LipschitzOnWith (C*K) (fun t => B*g t) W := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simp only [Real.dist_eq,← mul_sub,abs_mul,NNReal.coe_mul,coe_nnnorm,C,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (by
      simpa only [Real.dist_eq] using hLipW.dist_le_mul x hx y hy) (abs_nonneg B)).trans_eq (by ring)
  exact ⟨L+C*K,V∩W,inter_mem hV hW,(hLipV.mono inter_subset_left).add (hB.mono inter_subset_right)⟩

/-- No local gradient-inequality assumption: these conclusions use the
actual dissipative formula and positive radius alone. -/
theorem resonant_physical_corrected_energy_limit (rate T : ℝ) (p v : ℝ → Params I G)
    (hRate : 0 < rate) (hp : ContinuousOn p (Ici T))
    (hpos : ∀ t ≥ T, 0 < normSq (p t))
    (hzero : Tendsto p atTop (𝓝 0))
    (hq : Tendsto (fun t => normalizedCorrelation (p t)) atTop (𝓝 rate))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt p (v t) t)
    (hcl : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (p t))
    (hFTC : ∀ a b : ℝ, T ≤ a → a ≤ b → (∫ t in a..b, v t) = p b-p a) :
    ∃ B > 0, ∃ R ≥ T, ∃ ℓ : ℝ,
      let H t := energyGap rate (p t)/normSq (p t)+B*normSq (p t)
      Tendsto H atTop (𝓝 ℓ) ∧ ∀ t ≥ R, ℓ < H t := by
  let s t := normSq (p t)
  let δ t := energyGap rate (p t)
  let j t := scaleDerivative rate (p t)
  let D t := Real.sqrt (normSq (physicalAngularVelocity (p t) (v t))) / s t
  let A t := 4*(δ t/s t+j t)
  obtain ⟨R,hR,B,hB,L,hL,hDer⟩ :=
    resonant_corrected_quotient_dissipation rate T p v hRate hp hpos hzero hq hvel hcl hFTC
  let H t := δ t/s t+B*s t
  let w t := s t*(-(D t)^2-A t*(j t-δ t/s t)-B*s t*A t)
  have hHLip : LocallyLipschitzOn (Ici T) H :=
    locallyLipschitzOn_combine_scalar B (resonantQuotient_local_lip rate T p v hp hpos hvel hcl hFTC)
      (locallyLipschitzOn_normSq_of_integral_velocity rate T p v hp hvel hcl hFTC)
  have hStrict : ∀ᵐ t : ℝ, R < t → HasDerivAt H (w t) t ∧ w t < 0 := by
    filter_upwards [hDer] with t ht hrt
    obtain ⟨_,hd,hw⟩ := ht hrt
    have hst := hpos t (hR.trans hrt.le)
    refine ⟨hd,hw.trans_lt ?_⟩
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hst (add_pos_of_nonneg_of_pos (sq_nonneg _) hst))) (by norm_num)
  have hMono : AntitoneOn H (Ici R) :=
    antitoneOn_of_ae_hasDerivAt_nonpos (hHLip.mono fun _ hu => hR.trans hu)
      (hStrict.mono fun _ ht hr => ⟨(ht hr).1,(ht hr).2.le⟩)
  have hδ := (energyGap_antitone_of_zero_limit rate T p v hp hzero hpos hvel hcl hFTC).1
  have hBb : ∀ t ≥ R, 0 ≤ H t := by
    intro t ht
    have htT := hR.trans ht
    exact add_nonneg (div_nonneg (hδ t htT) (hpos t htT).le) (mul_nonneg hB.le (hpos t htT).le)
  obtain ⟨l,hl⟩ := MAIS.O5ExponentialAngular.antitone_tail_limit H R hMono ⟨0,hBb⟩
  have hle (t : ℝ) (ht : R ≤ t) : l ≤ H t :=
    le_of_tendsto hl ((eventually_ge_atTop t).mono (fun u hu => hMono ht (ht.trans hu) hu))
  refine ⟨B,hB,R,hR,l,hl,?_⟩
  intro t ht
  by_contra! hbad
  have heq (u : ℝ) (hu : t ≤ u) : H u = l :=
    le_antisymm ((hMono ht (ht.trans hu) hu).trans hbad) (hle u (ht.trans hu))
  have hM : volume (Ioo t (t+1)) ≠ 0 := by simp [Real.volume_Ioo]
  have hNe : NeBot (ae (volume.restrict (Ioo t (t+1)))) := by
    refine ae_neBot.2 ?_
    intro hZero
    have hApply := congrArg (fun μ : Measure ℝ => μ univ) hZero
    change (volume.restrict (Ioo t (t+1))) univ = (0 : Measure ℝ) univ at hApply
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter] at hApply
    exact hM (by simpa using hApply)
  haveI : NeBot (ae (volume.restrict (Ioo t (t+1)))) := hNe
  have hGood : ∀ᵐ u : ℝ ∂(volume.restrict (Ioo t (t+1))),
      (R < u → HasDerivAt H (w u) u ∧ w u < 0) ∧ u ∈ Ioo t (t+1) :=
    (ae_restrict_of_ae hStrict).and (ae_restrict_mem measurableSet_Ioo)
  obtain ⟨u, hu, hm⟩ := hGood.exists
  have hh := hu (ht.trans_lt hm.1)
  have hN : ∀ᶠ z in 𝓝 u, t < z := Ioi_mem_nhds hm.1
  have hConst : HasDerivAt H 0 u := (hasDerivAt_const u l).congr_of_eventuallyEq
    (hN.mono fun z hz => heq z hz.le)
  exact hh.2.ne (hh.1.unique hConst)

#print axioms resonant_physical_corrected_energy_limit
end
end MAIS.O5ExponentialAngular
