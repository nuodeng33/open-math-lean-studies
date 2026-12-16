import O50Dirichlet

/-! # MAIS-O50, issue #61: common component for every trajectory selection. -/
open ProbabilityTheory MeasureTheory Set Filter Topology
open scoped ENNReal
namespace O50
noncomputable section

variable {m k : ℕ} {σ S : ℝ}

/-- A4: take *all* nonzero rows, including rows with no positive activation.
For an entirely zero encoder the index is 1. -/
def alignment (p : Param m k) : ℝ := by
  classical
  exact if W p = 0 then 1 else
    sInf {t : ℝ | ∃ j, W p j ≠ 0 ∧
      (⨆ i, (W p j i)^2 / ∑ l, (W p j l)^2) = t}

theorem alignment_start [NeZero k] [NeZero m] (u : Sample m k) (hu : ∀ j i, u.1 j i ≠ 0) :
    alignment (start u) = obs u.1 := by
  classical
  have hr (j : Fin k) : W (start u) j ≠ 0 := fun hz => hu j 0 (congrFun hz 0)
  have hw : W (start u) ≠ 0 := fun hz => hr 0 (congrFun hz 0)
  rw [alignment, if_neg hw]
  change sInf _ = sInf (range fun j => ⨆ i, (W (start u) j i)^2 / ∑ l, (W (start u) j l)^2)
  congr 1
  ext t
  simp [hr]

def Selection (S : ℝ) (f : Sample m k → ℝ → Param m k) :=
  ∀ u, f u 0 = start u ∧ Flow (risk S) (f u)

/-- Cemetery convention: a nonconvergent path is in no real-valued outcome event. -/
def ends (f : Sample m k → ℝ → Param m k) (B : Set ℝ) :=
  {u | ∃ p, Tendsto (f u) atTop (𝓝 p) ∧ alignment p ∈ B}

theorem exact_hit [NeZero m] [NeZero k] (h0 : 0 ≤ S) (h1 : S ≤ 1)
    {f : Sample m k → ℝ → Param m k} (hf : Selection S f)
    (u : Sample m k) (he : u ∈ event m k) (hu : ∀ j i, u.1 j i ≠ 0) (B : Set ℝ) :
    u ∈ ends f B ↔ obs u.1 ∈ B := by
  obtain ⟨hinit,hflow⟩ := hf u
  have hi : Initial (f u 0) := hinit.symm ▸ (event_eq u).mp he
  have hfr : Tendsto (f u) atTop (𝓝 (start u)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact ((sign_freeze h0 h1 hi hflow t ht).trans hinit).symm
  rw [← alignment_start u hu]
  constructor
  · rintro ⟨p,hp,hp'⟩
    exact tendsto_nhds_unique hp hfr ▸ hp'
  · intro h
    exact ⟨_, hfr, h⟩

theorem mass_pos (m k : ℕ) (hk : 0 < k) : 0 < mass m k := by
  have h : 0 < (2:ℝ≥0∞)⁻¹ := by simp
  have hs : 1 - ((2:ℝ≥0∞)⁻¹)^m < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.pow_pos h _).ne'
  exact ENNReal.mul_pos_iff.mpr ⟨ENNReal.pow_pos h _, tsub_pos_of_lt (pow_lt_one₀ (zero_le _) hs hk.ne')⟩

theorem sign_component [NeZero m] [NeZero k] (hσ : 0 < σ) (h0 : 0 ≤ S) (h1 : S ≤ 1)
    {f : Sample m k → ℝ → Param m k} (hf : Selection S f)
    {B : Set ℝ} (hB : MeasurableSet B) :
    sampleLaw m k σ (event m k ∩ ends f B) = mass m k * Z m k B := by
  rw [← event_obs hσ hB]
  apply measure_congr
  filter_upwards [ae_weights m k hσ] with u hu
  change (u ∈ event m k ∧ u ∈ ends f B) = (u ∈ event m k ∧ obs u.1 ∈ B)
  by_cases he : u ∈ event m k
  · simp [he, exact_hit h0 h1 hf u he hu B]
  · simp [he]

/-- A measurable witness inside the terminal event even without a measurability
assumption on f. In particular all Borel selections inherit the lower bound. -/
theorem measurable_component [NeZero m] [NeZero k] (hσ : 0 < σ) (h0 : 0 ≤ S) (h1 : S ≤ 1)
    {f : Sample m k → ℝ → Param m k} (hf : Selection S f)
    {B : Set ℝ} (hB : MeasurableSet B) :
    ∃ D, MeasurableSet D ∧ D ⊆ event m k ∩ ends f B ∧
      sampleLaw m k σ D = mass m k * Z m k B := by
  let D := {u : Sample m k | (u ∈ event m k ∧ obs u.1 ∈ B) ∧ ∀ j i, u.1 j i ≠ 0}
  have hm : MeasurableSet D := by
    apply MeasurableSet.inter
    · exact measurable_event.inter ((mobs.comp measurable_fst) hB)
    · change MeasurableSet {u : Sample m k | ∀ j i, u.1 j i ≠ 0}
      simp only [setOf_forall]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun i =>
        (measurableSet_singleton (0:ℝ)).compl.preimage
          ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_fst))
  refine ⟨D, hm, ?_, ?_⟩
  · rintro u ⟨⟨he,hb⟩,hu⟩
    exact ⟨he, (exact_hit h0 h1 hf u he hu B).mpr hb⟩
  · rw [← event_obs hσ hB]
    apply measure_congr
    filter_upwards [ae_weights m k hσ] with u hu
    exact propext ⟨fun h => h.1, fun h => ⟨h,hu⟩⟩

/-- Full unconditional assertions of #61, part (3). -/
theorem issue61 (hm : 2 ≤ m) (hk : m ≤ k) (hσ : 0 < σ) (h0 : 0 ≤ S) (h1 : S < 1)
    (f : Sample m k → ℝ → Param m k) (hf : Selection S f) :
    0 < mass m k ∧ sampleLaw m k σ (event m k) = mass m k ∧
    (∀ u ∈ event m k, ∀ t, 0 ≤ t → f u t = start u) ∧
    (∀ B : Set ℝ, MeasurableSet B →
      sampleLaw m k σ (event m k ∩ ends f B) = mass m k * Z m k B ∧
      mass m k * Z m k B ≤ sampleLaw m k σ (ends f B)) := by
  letI : NeZero m := ⟨by omega⟩
  letI : NeZero k := ⟨by omega⟩
  refine ⟨mass_pos m k (by omega), event_mass m k hσ, ?_, ?_⟩
  · intro u hu t ht
    obtain ⟨hi,hflow⟩ := hf u
    exact (sign_freeze h0 h1.le (hi.symm ▸ (event_eq u).mp hu) hflow t ht).trans hi
  · intro B hB
    have h := sign_component hσ h0 h1.le hf hB
    exact ⟨h,h.symm.trans_le (measure_mono inter_subset_right)⟩

end
end O50

#print axioms O50.measurable_component
#print axioms O50.issue61
