module

public import WeightedActivation.Activation
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
namespace MultiplicationBudget.WeightedActivation
open FrequencyPacking Finset MeasureTheory
noncomputable section

open scoped BigOperators
variable {U V A : Finset ℕ} {r w : ℕ → ℝ} {buckets : ℕ → Finset ℕ} {q : ℂ} {x M : ℝ}

def kernel (w : ℕ → ℝ) (buckets : ℕ → Finset ℕ) (q : ℂ) (r : ℕ → ℝ)
    (U : Finset ℕ) (x : ℝ) :=
  Real.exp (-demand w buckets q r U x)

lemma integrable_event : IntegrableOn (event w buckets q r U V) (band M) := by
  exact (integrableOn_const (C := ticket r U V) (s := band M) (μ := volume)
    (by unfold band;finiteness)).indicator group_closed.measurableSet

lemma integrable_kernel : IntegrableOn (kernel w buckets q r U) (band M) := by
  unfold kernel
  simp_rw [expand]
  exact integrable_finsetSum _ fun _ _ => integrable_event

theorem single (mp : 0 < M) (ok : Aligned M w buckets U) (pos : ∀ k ∈ U, 0 ≤ r k)
    (q : ℂ) :
    (∫ x in band M, kernel w buckets q r U x) ≤ (1/M)*price r U := by
  unfold kernel price
  simp_rw [expand]
  rw [integral_finsetSum _ (fun _ _ => integrable_event),mul_sum]
  refine sum_le_sum fun V h => ?_
  have sub := mem_powerset.mp h
  have bound := simultaneous mp
    (show Aligned M w buckets V from fun k hk => ok k (sub hk)) q
  rw [event,setIntegral_indicator group_closed.measurableSet,setIntegral_const,
    smul_eq_mul]
  exact (mul_le_mul_of_nonneg_right bound (ticket_nonneg pos sub)).trans_eq
    (by rw [div_eq_mul_inv _ ((2:ℝ)^(cover V).card)];ring)

end
end MultiplicationBudget.WeightedActivation
