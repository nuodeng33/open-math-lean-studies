module
public import RollingFourier.ConditionalTail
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open MeasureTheory ProbabilityTheory Finset
noncomputable section
variable {Ω A : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

omit [StandardBorelSpace Ω] in
/-- Match one earlier proposal against the next independent proposal.
The old value is measurable with respect to the past; the fresh value
is measurable in a sigma-algebra independent of that past. Decompose on
the finite old labels and condition using independence. The resulting
conditional mean is at most the fresh atom cap. -/
theorem pair_match_conditional_mean (m c : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (hc : c ≤ mΩ) (hInd : Indep c m μ)
    (old : Ω → A) (v : A → ℤ) (fresh : Ω → ℤ) (z : ℤ) (cap : ℝ)
    (hold : Measurable[m] old) (hfresh : Measurable[c] fresh)
    (hcap : ∀ a, μ.real {ω | fresh ω = a} ≤ cap) :
    μ[(fun ω => if v (old ω)+fresh ω = z then (1:ℝ) else 0) | m] ≤ᵐ[μ]
      fun _ => cap := by
  classical
  let B := fun a : A => {ω | old ω = a}
  let g := fun a : A => ({ω | fresh ω = z-v a} : Set Ω).indicator (fun _ => (1:ℝ))
  let f := fun a : A => (B a).indicator (g a)
  have hb (a : A) : MeasurableSet[m] (B a) := hold (MeasurableSet.singleton a)
  have hg (a : A) : StronglyMeasurable[c] (g a) :=
    stronglyMeasurable_const.indicator (hfresh (MeasurableSet.singleton _))
  have hgi (a : A) : Integrable (g a) μ := (integrable_indicator_iff (hc _ (hfresh
    (MeasurableSet.singleton (z-v a))))).2 (integrable_const _).integrableOn
  have hfi (a : A) : Integrable (f a) μ :=
    (integrable_indicator_iff (hm _ (hb a))).2 (hgi a).integrableOn
  have hfun : (fun ω => if v (old ω)+fresh ω = z then (1:ℝ) else 0) =
      ∑ a : A, f a := by
    funext ω
    rw [Finset.sum_apply,Finset.sum_eq_single (old ω)]
    · rw [show f (old ω) ω = g (old ω) ω from Set.indicator_of_mem (show ω ∈ B (old ω) from rfl) _]
      dsimp [g]
      have he : fresh ω = z-v (old ω) ↔ v (old ω)+fresh ω = z := by omega
      by_cases h : fresh ω = z-v (old ω) <;> simp [Set.indicator,he,h]
    · intro a _ ha
      exact Set.indicator_of_notMem (by simpa [B,eq_comm] using ha) _
    · intro h
      exact (h (mem_univ _)).elim
  rw [hfun]
  have H := condExp_finsetSum (s := univ) (fun a _ => hfi a) m
  have hterm (a : A) : μ[f a | m] =ᵐ[μ] (B a).indicator
      (fun _ => μ.real {ω | fresh ω = z-v a}) := by
    have h₁ := condExp_indicator (hgi a) (hb a)
    have h₂ := condExp_indep_eq hc hm (hg a) hInd
    have hint : (∫ ω, g a ω ∂μ) = μ.real {ω | fresh ω = z-v a} := by
      dsimp [g]
      have hs : MeasurableSet[mΩ] {ω | fresh ω = z-v a} := hc _ (hfresh (MeasurableSet.singleton _))
      rw [integral_indicator_const _ hs,smul_eq_mul,mul_one]
    rw [hint] at h₂
    filter_upwards [h₁,h₂] with ω hr hs
    rw [hr]
    by_cases h : ω ∈ B a <;> simp [Set.indicator,h,hs]
  have hterms : ∀ᵐ ω ∂μ, ∀ a, (μ[f a | m]) ω = (B a).indicator
      (fun _ => μ.real {ω | fresh ω = z-v a}) ω := by
    rw [ae_all_iff]
    exact hterm
  filter_upwards [H,hterms] with ω hω hω'
  rw [hω,Finset.sum_apply]
  simp_rw [hω']
  rw [Finset.sum_eq_single (old ω)]
  · rw [Set.indicator_of_mem (show ω ∈ B (old ω) from rfl)]
    exact hcap _
  · intro a _ ha
    exact Set.indicator_of_notMem (by simpa [B,eq_comm] using ha) _
  · intro h
    exact (h (mem_univ _)).elim

omit [StandardBorelSpace Ω] in
/-- Sum the matching indicators for all earlier positions and stop
using any past-measurable event (e.g. no excessive multiplicity yet).
The conditional mean of this actual stopped pair increment is at most
number of earlier positions times the proposal atom cap. -/
theorem stopped_pair_conditional_mean (m c : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (hc : c ≤ mΩ) (hInd : Indep c m μ)
    (old : ℕ → Ω → A) (v : A → ℤ) (fresh : Ω → ℤ)
    (z : ℤ) (cap : ℝ) (hcap0 : 0 ≤ cap) (n : ℕ)
    (hold : ∀ i < n, Measurable[m] (old i)) (hfresh : Measurable[c] fresh)
    (hcap : ∀ a, μ.real {ω | fresh ω = a} ≤ cap)
    (E : Set Ω) (hE : MeasurableSet[m] E) :
    μ[E.indicator (fun ω => ∑ i ∈ range n,
      if v (old i ω)+fresh ω = z then (1:ℝ) else 0) | m] ≤ᵐ[μ]
      fun _ => (n:ℝ)*cap := by
  classical
  let f := fun i ω => if v (old i ω)+fresh ω = z then (1:ℝ) else 0
  have hfi (i : ℕ) (hi : i ∈ range n) : Integrable (f i) μ := by
    have hmeas : Measurable[mΩ] (fun ω => v (old i ω)+fresh ω) :=
      ((measurable_of_finite v).comp ((hold i (mem_range.1 hi)).mono hm le_rfl)).add (hfresh.mono hc le_rfl)
    exact Integrable.of_mem_Icc 0 1
      (Measurable.ite (hmeas (MeasurableSet.singleton _)) measurable_const measurable_const).aemeasurable
      (ae_of_all _ fun ω => by dsimp [f]; split <;> norm_num)
  have H := condExp_finsetSum hfi m
  have Hsum : μ[(fun ω => ∑ i ∈ range n, f i ω) | m] ≤ᵐ[μ] fun _ => (n:ℝ)*cap := by
    have hterms : ∀ᵐ ω ∂μ, ∀ i ∈ range n, (μ[f i | m]) ω ≤ cap := by
      rw [ae_all_iff]
      intro i
      by_cases hi : i ∈ range n
      · exact (pair_match_conditional_mean (mΩ := mΩ) m c hm hc hInd (old i) v fresh z cap
          (hold i (mem_range.1 hi)) hfresh hcap).mono (fun _ H _ => H)
      · exact ae_of_all _ fun _ h => (hi h).elim
    filter_upwards [H,hterms] with ω hω hω'
    have hfun : (fun ω => ∑ i ∈ range n, f i ω) = ∑ i ∈ range n, f i := by
      funext ω
      rw [Finset.sum_apply]
    rw [hfun,hω,Finset.sum_apply]
    calc
      _ ≤ ∑ _ ∈ range n, cap := sum_le_sum hω'
      _ = _ := by simp
  have Hstop := condExp_indicator
    (integrable_finsetSum (range n) (fun i hi => hfi i hi)) hE
  filter_upwards [Hstop,Hsum] with ω hω hsum
  rw [hω]
  by_cases h : ω ∈ E
  · rwa [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h]
    positivity

omit mΩ [StandardBorelSpace Ω] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- On a past-measurable stopping event that guarantees each earlier
value's multiplicity ≤B, the next pair increment is bounded by B.
This is the actual deterministic bound used in the stopped martingale. -/
theorem stopped_pair_increment_bound (old : ℕ → Ω → A) (v : A → ℤ)
    (fresh : Ω → ℤ) (n : ℕ) (z : ℤ) (B : ℝ) (hB : 0 ≤ B)
    (E : Set Ω)
    (hstop : ∀ ω ∈ E, ∀ a : ℤ,
      (∑ i ∈ range n, if v (old i ω)=a then (1:ℝ) else 0) ≤ B) :
    ∀ ω, E.indicator (fun ω => ∑ i ∈ range n,
      if v (old i ω)+fresh ω = z then (1:ℝ) else 0) ω ∈ Set.Icc (0:ℝ) B := by
  intro ω
  by_cases h : ω ∈ E
  · rw [Set.indicator_of_mem h]
    constructor
    · exact sum_nonneg fun i _ => by split <;> norm_num
    · have H := hstop ω h (z-fresh ω)
      have he (i : ℕ) : v (old i ω)+fresh ω = z ↔ v (old i ω)=z-fresh ω := by omega
      simpa only [he] using H
  · rw [Set.indicator_of_notMem h]
    exact ⟨le_rfl,hB⟩

end
end MultiplicationBudget.RollingFourier
