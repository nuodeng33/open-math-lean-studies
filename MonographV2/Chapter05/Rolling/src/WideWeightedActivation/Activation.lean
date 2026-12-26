module

public import WidePhasePacking.Packing

@[expose] public section
namespace MultiplicationBudget.WideWeightedActivation
open Finset MeasureTheory WeightedActivation WidePhasePacking
noncomputable section

open scoped BigOperators
variable {U V A : Finset ℕ} {r w : ℕ → ℝ} {buckets : ℕ → Finset ℕ} {q : ℝ} {x M : ℝ}
open scoped Classical

def demand (w : ℕ → ℝ) (buckets : ℕ → Finset ℕ) (q : ℝ) (r : ℕ → ℝ)
    (U : Finset ℕ) (x : ℝ) :=
  ∑ k ∈ U with ¬good w q (buckets k) x, r k

def event (w : ℕ → ℝ) (buckets : ℕ → Finset ℕ) (q : ℝ) (r : ℕ → ℝ)
    (U V : Finset ℕ) :=
  (group w buckets q V).indicator fun _ => ticket r U V

lemma event_nonneg (pos : ∀ k ∈ U, 0 ≤ r k) (sub : V ⊆ U) (x : ℝ) :
    0 ≤ event w buckets q r U V x :=
  Set.indicator_nonneg (fun _ _ => ticket_nonneg pos sub) x

lemma all_succeed (p : ℕ → Prop) (V : Finset ℕ) :
    (∏ k ∈ V, if p k then (1:ℝ) else 0) =
      if ∀ k ∈ V, p k then 1 else 0 := by
  split
  next all => exact prod_eq_one fun k hk => ite_eq_left (all k hk)
  next some =>
    push Not at some
    obtain ⟨k,mem,fail⟩ := some
    exact prod_eq_zero mem (ite_eq_right fail)

theorem expand (w : ℕ → ℝ) (buckets : ℕ → Finset ℕ) (q : ℝ) (r : ℕ → ℝ)
    (U : Finset ℕ) (x : ℝ) :
    Real.exp (-demand w buckets q r U x) =
      ∑ V ∈ U.powerset, event w buckets q r U V x := by
  let p := fun k => good w q (buckets k) x
  have h (k : ℕ) :
      Real.exp (-(if ¬p k then r k else 0)) =
        on r k*(if p k then 1 else 0) + off r k*1 := by
    by_cases ok : p k <;> simp [ok,on,off]
  unfold demand
  change Real.exp (-(∑ k ∈ U with ¬p k, r k)) = _
  rw [sum_filter,←sum_neg_distrib,Real.exp_sum]
  simp_rw [h]
  rw [←factor r U (fun k => if p k then 1 else 0) (fun _ => 1)]
  refine sum_congr rfl fun V _ => ?_
  rw [all_succeed p,prod_const_one,mul_one,event]
  split
  next all => rw [mul_one,Set.indicator_of_mem (show x ∈ group w buckets q V from all)]
  next fail => rw [mul_zero,Set.indicator_of_notMem (show x ∉ group w buckets q V from fail)]

end
end MultiplicationBudget.WideWeightedActivation
