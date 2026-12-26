module
public import RollingFourier.ForbiddenPairs
public import RollingFourier.TrialProcess

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset MeasureTheory OriginalOuter
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]

/-- The true single-candidate experiment: fresh Bernoulli trial and
two independent proposal labels. The product law is normalized and
does not condition on acceptance. -/
def candidateWeight (α : ℝ) (w : A → ℝ) (v : B → ℝ) :
    Bool × (A × B) → ℝ := prodWeight (trialWeight α) (prodWeight w v)

omit [Fintype A] [Fintype B] [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B] [MeasurableSingletonClass B] in
lemma candidateWeight_nonneg (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (w : A → ℝ) (v : B → ℝ) (hw : ∀ a, 0 ≤ w a) (hv : ∀ a, 0 ≤ v a)
    (p : Bool × (A × B)) : 0 ≤ candidateWeight α w v p :=
  mul_nonneg (trialWeight_nonneg α hα0 hα1 _) (mul_nonneg (hw _) (hv _))

omit [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B] [MeasurableSingletonClass B] in
lemma candidateWeight_total (α : ℝ) (w : A → ℝ) (v : B → ℝ)
    (hm : ∑ a, w a = 1) (hvm : ∑ b, v b = 1) :
    ∑ p, candidateWeight α w v p = 1 :=
  prodWeight_total (trialWeight α) (prodWeight w v) (trialWeight_total α)
    (prodWeight_total w v hm hvm)

def rejectionIndicator (x : A → ℤ) (y : B → ℤ) (F : Finset ℤ) (G : ℤ → Finset ℤ)
    (p : Bool × (A × B)) : ℝ :=
  if p.1 = true ∧ (x p.2.1 ∈ F ∨ y p.2.2 ∈ G (x p.2.1)) then 1 else 0

/-- The actual expected rejection indicator, before quota, is at most
α times the forbidden-pair mass bound. It follows from the true
independent Bernoulli/first input/second input product weights even when
the second forbidden set depends on first input. -/
theorem rejection_expectation_bound (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (w : A → ℝ) (x : A → ℤ) (v : B → ℝ) (y : B → ℤ)
    (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1)
    (hv : ∀ a, 0 ≤ v a) (hvm : ∑ a, v a = 1)
    (F : Finset ℤ) (G : ℤ → Finset ℤ) (c d : ℝ)
    (hF : setMass w x F ≤ c) (hG : ∀ a, setMass v y (G a) ≤ d) :
    (∫ p, rejectionIndicator x y F G p ∂
      (lawPMF (candidateWeight α w v) (candidateWeight_nonneg α hα0 hα1 w v hw hv)
        (candidateWeight_total α w v hm hvm)).toMeasure) ≤ α*(c+d) := by
  classical
  rw [law_integral,Fintype.sum_prod_type,Fintype.sum_bool]
  have H := forbidden_pair_mass w x v y F G c d hw hm hv hvm hF hG
  simp only [candidateWeight,prodWeight,trialWeight,rejectionIndicator,Bool.false_eq_true,
    false_and,ite_false,mul_zero,sum_const_zero,add_zero,true_and,ite_true]
  have hsum : (∑ p : A × B, α*(w p.1*v p.2) *
      (if x p.1 ∈ F ∨ y p.2 ∈ G (x p.1) then (1:ℝ) else 0)) =
      α*(∑ p : A × B, if x p.1 ∈ F ∨ y p.2 ∈ G (x p.1) then prodWeight w v p else 0) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    unfold prodWeight
    split <;> simp
  rw [hsum]
  exact mul_le_mul_of_nonneg_left H hα0

end
end MultiplicationBudget.RollingFourier
