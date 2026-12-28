module

public import WideWeightedActivation.Activation
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
namespace MultiplicationBudget.WideWeightedActivation
open Finset MeasureTheory WeightedActivation WidePhasePacking ActivationGrowth ActivationGeometry
noncomputable section

open scoped BigOperators
variable {U V A : Finset ℕ} {r w : ℕ → ℝ} {buckets : ℕ → Finset ℕ} {q : ℝ} {x M : ℝ}

def kernel (w : ℕ → ℝ) (buckets : ℕ → Finset ℕ) (q : ℝ) (r : ℕ → ℝ)
    (U : Finset ℕ) (x : ℝ) :=
  Real.exp (-demand w buckets q r U x)

lemma integrable_event : IntegrableOn (event w buckets q r U V) (FrequencyPacking.band M) := by
  exact (integrableOn_const (C := ticket r U V) (s := FrequencyPacking.band M) (μ := volume)
    (by unfold FrequencyPacking.band;finiteness)).indicator (measurable_group ..)

lemma integrable_kernel : IntegrableOn (kernel w buckets q r U) (FrequencyPacking.band M) := by
  unfold kernel
  simp_rw [expand]
  exact integrable_finsetSum _ fun _ _ => integrable_event

theorem single (mp : 0 < M) (ok : FrequencyPacking.Aligned M w buckets U) (pos : ∀ k ∈ U, 0 ≤ r k)
    (q : ℝ) :
    (∫ x in FrequencyPacking.band M, kernel w buckets q r U x) ≤ (1/M)*sizePrice r U length := by
  unfold kernel sizePrice expectedCost
  simp_rw [expand]
  rw [integral_finsetSum _ (fun _ _ => integrable_event),mul_sum]
  refine sum_le_sum fun V h => ?_
  have sub := mem_powerset.mp h
  have bound := simultaneous_wide mp
    (show FrequencyPacking.Aligned M w buckets V from fun k hk => ok k (sub hk)) q
  rw [event,setIntegral_indicator (measurable_group ..),setIntegral_const,
    smul_eq_mul]
  exact (mul_le_mul_of_nonneg_right bound (ticket_nonneg pos sub)).trans_eq
    (by ring)

end
end MultiplicationBudget.WideWeightedActivation
