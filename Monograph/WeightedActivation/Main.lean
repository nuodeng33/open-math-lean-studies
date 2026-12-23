module

public import WeightedActivation.Price

@[expose] public section
namespace MultiplicationBudget.WeightedActivation
open FrequencyPacking Finset MeasureTheory
noncomputable section

open scoped BigOperators
variable {U V A : Finset ℕ} {r w : ℕ → ℝ} {buckets : ℕ → Finset ℕ} {q : ℂ} {x M : ℝ}

variable {f : ℝ → ℝ} {c : ℝ → ℂ}

def Paid (f : ℝ → ℝ) (c : ℝ → ℂ) (w : ℕ → ℝ) (buckets : ℕ → Finset ℕ)
    (r : ℕ → ℝ) (U : Finset ℕ) :=
  ∀ x q, ‖c x-q‖ ≤ 1/128 → f x ≤ Real.exp (-demand w buckets q r U x)

lemma bound_by_sum {I : Type} [Fintype I] (v : I → ℝ) (pos : ∀ i, 0 ≤ v i) (i : I) :
    v i ≤ ∑ j, v j :=
  single_le_sum (f := v) (fun j _ => pos j) (mem_univ i)

lemma grid (disk : ∀ x, ‖c x‖ ≤ 1) (paid : Paid f c w buckets r U) (x : ℝ) :
    f x ≤ ∑ i : Mesh, kernel w buckets (center i) r U x := by
  obtain ⟨i,near⟩ := mesh _ (disk x)
  have one : f x ≤ kernel w buckets (center i) r U x := paid x _ near
  apply one.trans
  exact bound_by_sum (fun j => kernel w buckets (center j) r U x)
    (fun _ => Real.exp_nonneg _) i

theorem integral_bound (mp : 0 < M) (ok : Aligned M w buckets U) (pos : ∀ k ∈ U, 0 ≤ r k)
    (disk : ∀ x, ‖c x‖ ≤ 1) (paid : Paid f c w buckets r U)
    (integ : IntegrableOn f (band M)) :
    (∫ x in band M, f x) ≤ 2^20*(1/M)*price r U := by
  have bound := setIntegral_mono integ (g := fun x => ∑ i : Mesh,
    kernel w buckets (center i) r U x) (integrable_finsetSum _ (fun _ _ => integrable_kernel))
    (grid disk paid)
  rw [integral_finsetSum _ (fun _ _ => integrable_kernel)] at bound
  apply bound.trans
  apply le_trans (sum_le_sum fun i _ => single mp ok pos (center i))
  rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc ((2:ℝ)^20)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast size : (Fintype.card Mesh:ℝ) ≤ 2^20)
    (mul_nonneg (by positivity) (price_nonneg pos))

end
end MultiplicationBudget.WeightedActivation
