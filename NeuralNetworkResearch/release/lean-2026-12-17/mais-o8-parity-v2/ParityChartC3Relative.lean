import ParityChartC3Weak
/-! # The support-edge step in Appendix C.5: additive error becomes genuine relative error. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal NNReal BoundedContinuousFunction

def density (ν : Measure ℝ) (p : ℝ→ℝ) := ν.withDensity (fun s => ENNReal.ofReal (p s))

theorem relative_density_limit {ν ρ : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    {p : ℝ→ℝ} (hp : Measurable p) [IsFiniteMeasure (density ν p)]
    {e g : ℝ} (he : 0 ≤ e) (hg : 0 < g)
    (hgap : ∀ᵐ s ∂ν, p s = 0 ∨ g ≤ p s)
    (hupper : ρ ≤ density ν p + ENNReal.ofReal e • ν)
    (hlower : density ν p ≤ ρ + ENNReal.ofReal e • ν)
    {tail : ℕ→ℝ} (htend : Tendsto tail atTop (𝓝 0))
    (htail : ∀ J, ∃ C : ℝ≥0∞, ρ ≤ C • density ν p + ENNReal.ofReal (tail J) • ν) :
    ∃ q : ℝ→ℝ, Measurable q ∧ ρ = density ν q ∧
      ∀ᵐ s ∂ν, 0 ≤ p s ∧ 0 ≤ q s ∧ |q s-p s| ≤ (e/g)*p s := by
  let μ := density ν p
  have hμ : μ ≪ ν := withDensity_absolutelyContinuous _ _
  have hrho : ρ ≪ ν := (absolutelyContinuous_of_le hupper).trans
    (hμ.add_left smul_absolutelyContinuous)
  let q := fun s => (ρ.rnDeriv ν s).toReal
  have hqm : Measurable q := ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv _ _)
  have hq0 (s : ℝ) : 0 ≤ q s := ENNReal.toReal_nonneg
  have hq : ρ = density ν q := by
    have hm := Measure.withDensity_rnDeriv_eq ρ ν hrho
    rw [←hm]
    apply withDensity_congr_ae
    filter_upwards [Measure.rnDeriv_lt_top ρ ν] with s hs
    exact (ENNReal.ofReal_toReal hs.ne).symm
  have hp0 : ∀ᵐ s ∂ν, 0 ≤ p s := hgap.mono fun _ h =>
    h.elim (fun h => h.ge) (fun h => hg.le.trans h)
  let P : ℝ→ℝ≥0∞ := fun s => ENNReal.ofReal (p s)
  let Q : ℝ→ℝ≥0∞ := fun s => ENNReal.ofReal (q s)
  let E : ℝ→ℝ≥0∞ := fun _ => ENNReal.ofReal e
  have hP : Measurable P := ENNReal.measurable_ofReal.comp hp
  have hQ : Measurable Q := ENNReal.measurable_ofReal.comp hqm
  have hE : Measurable E := measurable_const
  have hpe : ν.withDensity (P+E) = μ+ENNReal.ofReal e • ν := by
    rw [withDensity_add_left hP E,show ν.withDensity E = ENNReal.ofReal e • ν from withDensity_const _]
    rfl
  have hqe : ν.withDensity (Q+E) = ρ+ENNReal.ofReal e • ν := by
    rw [withDensity_add_left hQ E,show ν.withDensity E = ENNReal.ofReal e • ν from withDensity_const _]
    exact congrArg (· + ENNReal.ofReal e • ν) hq.symm
  have hmF : (ν.withDensity (P+E)) univ ≠ ∞ := by
    rw [hpe,Measure.add_apply,smul_apply,smul_eq_mul]
    exact ENNReal.add_ne_top.mpr ⟨measure_ne_top (density ν p) _,ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν _)⟩
  have hrF : (ν.withDensity (Q+E)) univ ≠ ∞ := by
    rw [hqe,Measure.add_apply,smul_apply,smul_eq_mul]
    exact ENNReal.add_ne_top.mpr ⟨measure_ne_top ρ _,ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν _)⟩
  have hU : ∀ᵐ s ∂ν, ENNReal.ofReal (q s) ≤ ENNReal.ofReal (p s) + ENNReal.ofReal e :=
    density_ae_le (f:=Q) (g:=P+E) hQ (hP.add hE)
      (by rw [hpe]; change density ν q ≤ _; rw [←hq]; exact hupper) hmF
  have hL : ∀ᵐ s ∂ν, ENNReal.ofReal (p s) ≤ ENNReal.ofReal (q s) + ENNReal.ofReal e :=
    density_ae_le (f:=P) (g:=Q+E) hP (hQ.add hE) (by rw [hqe]; exact hlower) hrF
  let Z := {s | p s = 0}
  have hZ : MeasurableSet Z := measurableSet_eq_fun hp measurable_const
  have hZ0 : μ Z = 0 := by
    unfold μ density
    rw [withDensity_apply _ hZ]
    have hh : (fun s => ENNReal.ofReal (p s)) =ᵐ[ν.restrict Z] fun _ => 0 := by
      filter_upwards [ae_restrict_mem hZ] with s hs
      change p s = 0 at hs
      rw [hs,ENNReal.ofReal_zero]
    rw [lintegral_congr_ae hh,lintegral_zero]
  have hZ1 : ρ Z = 0 := by
    apply le_antisymm _ (zero_le _)
    have hh (J : ℕ) : ρ Z ≤ ENNReal.ofReal (tail J) * ν Z := by
      obtain ⟨C,hC⟩ := htail J
      have h0 := hC Z
      change ρ Z ≤ C * μ Z + ENNReal.ofReal (tail J) * ν Z at h0
      rw [hZ0,mul_zero,zero_add] at h0
      exact h0
    have hlim : Tendsto (fun J => ENNReal.ofReal (tail J) * ν Z) atTop (𝓝 0) := by
      have he' : Tendsto (fun J => ENNReal.ofReal (tail J)) atTop (𝓝 0) := by
        simpa only [ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp htend
      simpa only [zero_mul] using ENNReal.Tendsto.mul_const he' (Or.inr (measure_ne_top _ _))
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hh
  have hzq : ∀ᵐ s ∂ν, p s = 0 → q s = 0 := by
    rw [hq,density,withDensity_apply _ hZ,lintegral_eq_zero_iff hQ] at hZ1
    filter_upwards [(ae_restrict_iff' hZ).mp hZ1] with s hs hps
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp (hs hps)) (hq0 s)
  refine ⟨q,hqm,hq,?_⟩
  filter_upwards [hgap,hp0,hU,hL,hzq] with s hs hp' hU' hL' hz
  refine ⟨hp',hq0 s,?_⟩
  rcases hs with h0|hpos
  · simp [h0,hz h0]
  rw [←ENNReal.ofReal_add hp' he] at hU'
  rw [←ENNReal.ofReal_add (hq0 s) he] at hL'
  have hU'' := (ENNReal.ofReal_le_ofReal_iff (add_nonneg hp' he)).mp hU'
  have hL'' := (ENNReal.ofReal_le_ofReal_iff (add_nonneg (hq0 s) he)).mp hL'
  exact (abs_le.mpr (by constructor <;> linarith only [hU'',hL''] : -e ≤ q s-p s ∧ q s-p s ≤ e)).trans
    (calc e = (e/g)*g := (div_mul_cancel₀ _ hg.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left hpos (div_nonneg he hg.le))

#print axioms relative_density_limit


end MAIS.CoinLine.ParityChart
