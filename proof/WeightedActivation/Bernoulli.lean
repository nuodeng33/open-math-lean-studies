module

public import FrequencyPacking.Main

@[expose] public section
namespace MultiplicationBudget.WeightedActivation
open FrequencyPacking Finset MeasureTheory
noncomputable section

open scoped BigOperators
variable {U V A : Finset ℕ} {r w : ℕ → ℝ} {buckets : ℕ → Finset ℕ} {q : ℂ} {x M : ℝ}

def off (r : ℕ → ℝ) (k : ℕ) := Real.exp (-r k)
def on (r : ℕ → ℝ) (k : ℕ) := 1 - off r k

def ticket (r : ℕ → ℝ) (U V : Finset ℕ) :=
  (∏ k ∈ V, on r k) * ∏ k ∈ U \ V, off r k

lemma off_nonneg (r : ℕ → ℝ) (k : ℕ) : 0 ≤ off r k := Real.exp_nonneg _

lemma on_nonneg {k : ℕ} (pos : 0 ≤ r k) : 0 ≤ on r k :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr pos))

lemma ticket_nonneg (pos : ∀ k ∈ U, 0 ≤ r k) (sub : V ⊆ U) : 0 ≤ ticket r U V :=
  mul_nonneg (prod_nonneg fun k hk => on_nonneg (pos k (sub hk)))
    (prod_nonneg fun k _ => off_nonneg r k)

lemma factor (r : ℕ → ℝ) (U : Finset ℕ) (a b : ℕ → ℝ) :
    (∑ V ∈ U.powerset, ticket r U V*((∏ k ∈ V, a k)*∏ k ∈ U \ V, b k)) =
      ∏ k ∈ U, (on r k*a k + off r k*b k) := by
  rw [Finset.prod_add (fun k => on r k*a k) (fun k => off r k*b k)]
  refine sum_congr rfl fun V _ => ?_
  rw [prod_mul_distrib,prod_mul_distrib,ticket]
  ring

lemma total (r : ℕ → ℝ) (U : Finset ℕ) : (∑ V ∈ U.powerset, ticket r U V) = 1 := by
  simpa [on] using factor r U (fun _ => 1) (fun _ => 1)

def price (r : ℕ → ℝ) (U : Finset ℕ) :=
  ∑ V ∈ U.powerset, ticket r U V*((2:ℝ)^(cover V).card)⁻¹

lemma price_nonneg (pos : ∀ k ∈ U, 0 ≤ r k) : 0 ≤ price r U :=
  sum_nonneg fun _ h => mul_nonneg (ticket_nonneg pos (mem_powerset.mp h)) (by positivity)

end
end MultiplicationBudget.WeightedActivation
