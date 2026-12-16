import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

open ProbabilityTheory MeasureTheory Set Filter
open scoped ENNReal NNReal

/-! # MAIS-O50: event probabilities and pushforward identities
Equalities of restricted, unnormalized measures simultaneously give the
mass of the event and the full conditional law of the observed variable. -/
namespace O50
noncomputable section

section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} [IsFiniteMeasure μ] {s : Set X} {f : X → Y} {c : ℝ≥0∞}

def Factor (μ : Measure X) (s : Set X) (f : X → Y) (c : ℝ≥0∞) :=
  (μ.restrict s).map f = c • μ.map f

omit [IsFiniteMeasure μ] in
theorem Factor.eval (H : Factor μ s f c) (hf : Measurable f) {B : Set Y}
    (hB : MeasurableSet B) :
    μ ((f ⁻¹' B) ∩ s) = c * μ (f ⁻¹' B) := by
  rw [← Measure.restrict_apply (hf hB), ← Measure.map_apply hf hB,
      show _ = _ from H, Measure.smul_apply, smul_eq_mul, Measure.map_apply hf hB]

omit [IsFiniteMeasure μ] in
theorem Factor.mass [IsProbabilityMeasure μ] (H : Factor μ s f c) (hf : Measurable f) :
    μ s = c := by simpa using H.eval hf MeasurableSet.univ

theorem Factor.compl (H : Factor μ s f c) (hs : MeasurableSet s) (hf : Measurable f) :
    Factor μ sᶜ f (1-c) := by
  unfold Factor
  ext B hB
  rw [Measure.map_apply hf hB, Measure.restrict_apply (hf hB), Measure.smul_apply,
    smul_eq_mul, Measure.map_apply hf hB, ENNReal.sub_mul (fun _ _ => measure_ne_top _ _),
    one_mul, ← H.eval hf hB]
  have ht := measure_inter_add_diff (μ:=μ) (f ⁻¹' B) hs
  rw [← ht, ENNReal.add_sub_cancel_left (measure_ne_top _ _)]
  rfl

theorem Factor.iid (H : Factor μ s f c) (hf : Measurable f) (ι : Type*) [Fintype ι] :
    Factor (Measure.pi fun _ : ι => μ) (Set.univ.pi fun _ => s)
      (fun x i => f (x i)) (c ^ Fintype.card ι) := by
  unfold Factor
  rw [Measure.restrict_pi_pi, Measure.pi_map_pi (f:=fun _ : ι => f)
      (fun _ => hf.aemeasurable), Measure.pi_map_pi (f:=fun _ : ι => f)
      (fun _ => hf.aemeasurable)]
  apply Measure.pi_eq
  intro u _
  rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi]
  have he (i : ι) : ((μ.restrict s).map f) (u i) = c * μ.map f (u i) := by
    rw [show _ = _ from H, Measure.smul_apply,smul_eq_mul]
  simp only [he,Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

end

def gauss (σ : ℝ) := gaussianReal 0 ⟨σ^2, sq_nonneg _⟩

instance (σ : ℝ) : IsProbabilityMeasure (gauss σ) := by unfold gauss; infer_instance

theorem zero_null {σ : ℝ} (hσ : 0 < σ) : gauss σ {0} = 0 := by
  have hi : (⟨σ^2, sq_nonneg _⟩ : ℝ≥0) ≠ 0 := by
    intro h
    have h' : σ^2 = 0 := congrArg (fun t : ℝ≥0 => (t:ℝ)) h
    nlinarith
  letI : NoAtoms (gauss σ) := noAtoms_gaussianReal hi
  exact measure_singleton 0

private theorem reflect {σ : ℝ} {A : Set ℝ} (hA : MeasurableSet A)
    (he : ∀ x : ℝ, -x ∈ A ↔ x ∈ A) :
    gauss σ (A ∩ Iio 0) = gauss σ (A ∩ Ioi 0) := by
  have h : (gauss σ).map (fun x => -x) = gauss σ := by simp [gauss, gaussianReal_map_neg]
  have heq : (fun x : ℝ => -x) ⁻¹' (A ∩ Ioi 0) = A ∩ Iio 0 := by
    ext x; simp [he]
  rw [← heq, ← Measure.map_apply (by fun_prop) (hA.inter measurableSet_Ioi), h]

theorem square_factor {σ : ℝ} (hσ : 0 < σ) :
    Factor (gauss σ) (Ioi 0) (fun x : ℝ => x^2) (2:ℝ≥0∞)⁻¹ := by
  unfold Factor
  ext B hB
  have hf : Measurable (fun x : ℝ => x^2) := by fun_prop
  rw [Measure.map_apply hf hB, Measure.restrict_apply (hf hB), Measure.smul_apply,
    smul_eq_mul, Measure.map_apply hf hB]
  let A := (fun x : ℝ => x^2) ⁻¹' B
  have hpos := reflect (σ:=σ) (hf hB) (by intro x; simp)
  have hdiff : gauss σ (A \ Ioi 0) = gauss σ (A ∩ Iio 0) := by
    apply measure_congr
    have ha : ∀ᵐ x ∂gauss σ, x ≠ 0 := by rw [ae_iff]; simpa using zero_null hσ
    filter_upwards [ha] with x hx
    change (x ∈ A ∧ ¬ 0 < x) = (x ∈ A ∧ x < 0)
    simp [le_iff_lt_or_eq, hx]
  have he : gauss σ A = 2 * gauss σ (A ∩ Ioi 0) := by
    rw [← measure_inter_add_diff A measurableSet_Ioi, hdiff]
    exact (congrArg (_ + ·) hpos).trans (two_mul _).symm
  change gauss σ (A ∩ Ioi 0) = (2:ℝ≥0∞)⁻¹ * gauss σ A
  rw [he, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

theorem negative_mass {σ : ℝ} (hσ : 0 < σ) : gauss σ (Iio 0) = (2:ℝ≥0∞)⁻¹ := by
  have e := reflect (σ:=σ) MeasurableSet.univ (by simp)
  simpa using e.trans (by simpa using (square_factor hσ).mass (by fun_prop) :
    gauss σ (Set.univ ∩ Ioi 0) = (2:ℝ≥0∞)⁻¹)

end
end O50

#print axioms O50.Factor.iid
#print axioms O50.square_factor
#print axioms O50.negative_mass
