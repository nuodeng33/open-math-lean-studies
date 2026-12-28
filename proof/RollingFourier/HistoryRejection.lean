module
public import RollingFourier.HistoryFiltration
public import RollingFourier.ConditionalTail

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal
noncomputable section
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

abbrev Experiment (A : Type) := (ℕ → Bool) × (ℕ → A)

/-- The actual product experiment supplies independent coins and
proposal values in advance. The history reveals only the used prefix. -/
def experimentMeasure (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (p : PMF A) :
    Measure (Experiment A) :=
  (Measure.infinitePi (fun _ : ℕ => (trialPMF α hα0 hα1).toMeasure)).prod
    (Measure.infinitePi (fun _ : ℕ => p.toMeasure))

instance (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (p : PMF A) :
    IsProbabilityMeasure (experimentMeasure α hα0 hα1 p) := by unfold experimentMeasure; infer_instance

def historyAt (W : ℕ) (allowed : RevealedHistory A → A → Bool) (i : ℕ) (ω : Experiment A) :=
  revealHistory W allowed ω.1 ω.2 i

/-- Rejection indicator as a function of the actual history before and
after the candidate, not of unused future proposals. -/
def rejectionAt (W : ℕ) (allowed : RevealedHistory A → A → Bool) (i : ℕ) (ω : Experiment A) : ℝ :=
  ((historyAt W allowed (i+1) ω).rejected-(historyAt W allowed i ω).rejected:ℕ)

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
lemma rejectionAt_formula (W : ℕ) (allowed : RevealedHistory A → A → Bool)
    (i : ℕ) (ω : Experiment A) :
    rejectionAt W allowed i ω =
      if (historyAt W allowed i ω).accepted < W ∧ ω.1 i = true ∧
          allowed (historyAt W allowed i ω) (ω.2 (historyAt W allowed i ω).proposals.length) = false
      then 1 else 0 := by
  unfold rejectionAt historyAt
  rw [revealed_rejection_increment]
  split <;> norm_num

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
lemma rejectionAt_bounded (W : ℕ) (allowed : RevealedHistory A → A → Bool) (i : ℕ) (ω : Experiment A) :
    rejectionAt W allowed i ω ∈ Set.Icc (0:ℝ) 1 := by
  rw [rejectionAt_formula]
  split <;> norm_num

lemma historyAt_measurable (W : ℕ) (allowed : RevealedHistory A → A → Bool) (i : ℕ) :
    Measurable[(historyFiltration W allowed) i,⊤] (historyAt W allowed i) :=
  comap_measurable _

lemma rejectionAt_adapted (W : ℕ) (allowed : RevealedHistory A → A → Bool) (i : ℕ) :
    StronglyMeasurable[(historyFiltration W allowed) (i+1)] (rejectionAt W allowed i) := by
  have hnew := historyAt_measurable W allowed (i+1)
  have hold := (historyAt_measurable W allowed i).mono
    ((historyFiltration W allowed).mono (Nat.le_succ i)) le_rfl
  apply Measurable.stronglyMeasurable
  have hN : Measurable[(⊤ : MeasurableSpace (RevealedHistory A))] (fun h => h.rejected) := fun _ _ => trivial
  exact ((measurable_from_top : Measurable[⊤, _] (fun n : ℕ => (n : ℝ))).comp ((hN.comp hnew).sub (hN.comp hold)))

/-- Conditional rejection mean in the actual adaptive experiment.
For each history the rejected subset of the proposal law may be
different. The next unread proposal and trial coin remain fresh
by exact history-cylinder factorization, so the conditional mean is
α times the rejected-set probability, or zero when quota is filled.
The only bound premise is a bound for that history's forbidden pair
mass, supplied by ForbiddenPairs for LOCAL-FLAG exclusions. -/
theorem actual_rejection_conditional_bound (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (p : PMF A) (W : ℕ) (allowed : RevealedHistory A → A → Bool)
    (bound : RevealedHistory A → ℝ) (hbound0 : ∀ h, 0 ≤ bound h)
    (hbound : ∀ h, p.toMeasure.real {a | allowed h a = false} ≤ bound h)
    (i : ℕ) :
    let μ := experimentMeasure α hα0 hα1 p
    μ[rejectionAt W allowed i | (historyFiltration W allowed) i] ≤ᵐ[μ]
      fun ω => α*bound (historyAt W allowed i ω) := by
  classical
  let μ := experimentMeasure α hα0 hα1 p
  let H := historyAt W allowed i
  let X := rejectionAt W allowed i
  have hXi : Integrable X μ := Integrable.of_mem_Icc 0 1
    (((rejectionAt_adapted W allowed i).mono ((historyFiltration W allowed).le _)).measurable.aemeasurable)
    (ae_of_all _ (rejectionAt_bounded W allowed i))
  change μ[X | _] ≤ᵐ[μ] fun ω => α*bound (H ω)
  apply history_conditional_bound H ((revealHistory_measurable W allowed i).comap_le)
    X hXi (fun h => α*bound h)
  intro h
  let E := {ω : Experiment A | H ω=h}
  have hE : MeasurableSet E := ((revealHistory_measurable W allowed i)
    (MeasurableSpace.measurableSet_top : MeasurableSet[⊤] {h}))
  by_cases hnon : ∃ ω, H ω=h
  · obtain ⟨ω₀,h₀⟩ := hnon
    by_cases hactive : h.accepted < W
    · let C : Set Bool := {true}
      let S : Set A := {a | allowed h a=false}
      let F := {ω : Experiment A | ω.1 i ∈ C ∧ ω.2 h.proposals.length ∈ S}
      have hS : MeasurableSet S := (Set.toFinite S).measurableSet
      have hC : MeasurableSet C := MeasurableSet.singleton _
      have hF : MeasurableSet F := by
        have h1 : MeasurableSet {ω : Experiment A | ω.1 i ∈ C} :=
          ((measurable_pi_apply i).comp measurable_fst) hC
        have h2 : MeasurableSet {ω : Experiment A | ω.2 h.proposals.length ∈ S} :=
          ((measurable_pi_apply h.proposals.length).comp measurable_snd) hS
        exact h1.inter h2
      have hXeq : ∀ ω ∈ E, X ω = F.indicator (fun _ => (1:ℝ)) ω := by
        intro ω hω
        change H ω = h at hω
        unfold X
        rw [rejectionAt_formula]
        change (if (H ω).accepted < W ∧ ω.1 i=true ∧ allowed (H ω) (ω.2 (H ω).proposals.length)=false then 1 else 0) = _
        rw [hω]
        simp [hactive,F,C,S,Set.indicator]
      have hprob := history_fresh_pair_probability α hα0 hα1 p W allowed ω₀.1 ω₀.2 i
        C S (MeasurableSet.singleton _) hS
      change experimentMeasure α hα0 hα1 p
          ({ω : Experiment A | H ω=H ω₀} ∩
            {ω | ω.1 i ∈ C ∧ ω.2 (H ω₀).proposals.length ∈ S}) =
        μ {ω | H ω=H ω₀} * (trialPMF α hα0 hα1).toMeasure C * p.toMeasure S at hprob
      rw [h₀] at hprob
      have hcoin : (trialPMF α hα0 hα1).toMeasure.real C = α :=
        (law_singleton_probability (trialWeight α) (trialWeight_nonneg α hα0 hα1) (trialWeight_total α) true).trans (by simp [trialWeight])
      calc
        _ = ∫ ω in E, F.indicator (fun _ => (1:ℝ)) ω ∂μ := setIntegral_congr_fun hE hXeq
        _ = μ.real (F ∩ E) := by rw [integral_indicator_const _ hF,measureReal_restrict_apply hF,smul_eq_mul,mul_one]
        _ = μ.real E * α * p.toMeasure.real S := by
          rw [Set.inter_comm,measureReal_def,hprob,ENNReal.toReal_mul,ENNReal.toReal_mul]
          change μ.real E * (trialPMF α hα0 hα1).toMeasure.real C * p.toMeasure.real S = _
          rw [hcoin]
        _ ≤ _ := by
          have H := mul_le_mul_of_nonneg_left (hbound h) (mul_nonneg (measureReal_nonneg (μ := μ) (s := E)) hα0)
          change μ.real E * α * p.toMeasure.real S ≤ α * bound h * μ.real E
          linarith
    · have hzero : ∀ ω ∈ E, X ω=0 := by
        intro ω hω
        unfold X
        rw [rejectionAt_formula]
        change historyAt W allowed i ω = h at hω
        rw [hω]
        simp [hactive]
      rw [setIntegral_congr_fun hE hzero,integral_zero]
      positivity [hbound0 h]
  · have he : E = ∅ := Set.eq_empty_iff_forall_notMem.2 fun ω hω => hnon ⟨ω,hω⟩
    change (∫ ω in E, X ω ∂μ) ≤ α * bound h * μ.real E
    rw [he]
    simp

end
end MultiplicationBudget.RollingFourier
