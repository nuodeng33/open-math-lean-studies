module

public import WeightedActivation.Bernoulli
public import Mathlib.Analysis.Complex.Exponential

/-! Independent finite bucket activations: a pointwise multiplicative price bound
implies an exponential expectation bound. No frequency-packing geometry is used. -/
@[expose] public section
namespace MultiplicationBudget.ActivationGrowth
open Finset WeightedActivation
noncomputable section
open scoped BigOperators

def expectedCost (r : ℕ → ℝ) (U : Finset ℕ) (cost : Finset ℕ → ℝ) : ℝ :=
  ∑ V ∈ U.powerset, ticket r U V * cost V

def activeCoeff (R : Finset ℕ) (a : ℝ) (k : ℕ) : ℝ :=
  if k ∈ R then a else 1

def inactiveCoeff (H : Finset ℕ) (L : ℝ) (k : ℕ) : ℝ :=
  if k ∈ H then L else 1

def effect (r : ℕ → ℝ) (H R : Finset ℕ) (L a : ℝ) (k : ℕ) : ℝ :=
  (if k ∈ H then (L - 1)*off r k else 0) -
    (if k ∈ R then (1-a)*on r k else 0)

lemma active_nonneg {a : ℝ} (ha : 0 ≤ a) (R : Finset ℕ) (k : ℕ) :
    0 ≤ activeCoeff R a k := by
  unfold activeCoeff
  split <;> positivity

lemma inactive_nonneg {L : ℝ} (hL : 0 ≤ L) (H : Finset ℕ) (k : ℕ) :
    0 ≤ inactiveCoeff H L k := by
  unfold inactiveCoeff
  split <;> positivity

lemma active_prod (V R : Finset ℕ) (a : ℝ) :
    (∏ k ∈ V, activeCoeff R a k) = a^(V ∩ R).card := by
  unfold activeCoeff
  rw [Finset.prod_ite_mem,Finset.prod_const]

lemma inactive_prod {U H : Finset ℕ} (hH : H ⊆ U) (V : Finset ℕ) (L : ℝ) :
    (∏ k ∈ U \ V, inactiveCoeff H L k) = L^(H \ V).card := by
  have e : (U \ V) ∩ H = H \ V := by
    ext k
    simp only [mem_inter,mem_sdiff]
    constructor
    · rintro ⟨⟨_,hn⟩,hh⟩
      exact ⟨hh,hn⟩
    · rintro ⟨hh,hn⟩
      exact ⟨⟨hH hh,hn⟩,hh⟩
  unfold inactiveCoeff
  rw [Finset.prod_ite_mem,e,Finset.prod_const]

lemma factor_effect (r : ℕ → ℝ) (H R : Finset ℕ) (L a : ℝ) (k : ℕ) :
    on r k*activeCoeff R a k + off r k*inactiveCoeff H L k =
      effect r H R L a k + 1 := by
  by_cases h : k ∈ H <;> by_cases t : k ∈ R <;>
    simp only [activeCoeff,inactiveCoeff,effect,h,t,ite_true,ite_false,on] <;> ring

lemma effect_sum (r : ℕ → ℝ) {U H R : Finset ℕ} (hH : H ⊆ U) (hR : R ⊆ U)
    (L a : ℝ) :
    (∑ k ∈ U, effect r H R L a k) =
      (L-1)*(∑ k ∈ H, off r k) - (1-a)*(∑ k ∈ R, on r k) := by
  simp only [effect,Finset.sum_sub_distrib,Finset.sum_ite_mem,
    Finset.inter_eq_right.mpr hH,Finset.inter_eq_right.mpr hR,Finset.mul_sum]

/-- This estimate retains finite nonnegative activation weights. The exponent
uses the sharper coefficient L-1. The thick and remote sets are allowed to be
disjoint as in the application, but disjointness is not needed in the algebra. -/
theorem expectation_bound (r : ℕ → ℝ) {U H R : Finset ℕ}
    (hH : H ⊆ U) (hR : R ⊆ U) (hr : ∀ k ∈ U, 0 ≤ r k)
    (cost : Finset ℕ → ℝ) (b L a : ℝ) (hb : 0 ≤ b) (hL : 0 ≤ L) (ha : 0 ≤ a)
    (point : ∀ V ⊆ U, cost V ≤ b*(L^(H \ V).card * a^(V ∩ R).card)) :
    expectedCost r U cost ≤ b*Real.exp
      ((L-1)*(∑ k ∈ H, off r k) - (1-a)*(∑ k ∈ R, on r k)) := by
  let ac := activeCoeff R a
  let bc := inactiveCoeff H L
  have prodBound : (∏ k ∈ U, (on r k*ac k + off r k*bc k)) ≤
      Real.exp (∑ k ∈ U, effect r H R L a k) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun k hk => ?_) (fun k _ => ?_)
    · exact add_nonneg (mul_nonneg (on_nonneg (hr k hk)) (active_nonneg ha R k))
        (mul_nonneg (off_nonneg r k) (inactive_nonneg hL H k))
    · rw [show on r k*ac k + off r k*bc k = effect r H R L a k + 1 from
          factor_effect r H R L a k]
      exact Real.add_one_le_exp _
  calc
    expectedCost r U cost ≤ ∑ V ∈ U.powerset,
        ticket r U V * (b*((∏ k ∈ V, ac k)*(∏ k ∈ U \ V, bc k))) := by
      unfold expectedCost
      refine Finset.sum_le_sum fun V hV => ?_
      apply mul_le_mul_of_nonneg_left _ (ticket_nonneg hr (mem_powerset.mp hV))
      change cost V ≤ b*((∏ k ∈ V, activeCoeff R a k)*
        (∏ k ∈ U \ V, inactiveCoeff H L k))
      rw [active_prod,inactive_prod hH,mul_comm (a^(V ∩ R).card) (L^(H \ V).card)]
      exact point V (mem_powerset.mp hV)
    _ = b*(∑ V ∈ U.powerset, ticket r U V*((∏ k ∈ V, ac k)*∏ k ∈ U \ V, bc k)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun V _ => ?_
      ring
    _ = b*(∏ k ∈ U, (on r k*ac k + off r k*bc k)) := by rw [factor]
    _ ≤ b*Real.exp (∑ k ∈ U, effect r H R L a k) :=
      mul_le_mul_of_nonneg_left prodBound hb
    _ = _ := by rw [effect_sum r hH hR L a]

end
end MultiplicationBudget.ActivationGrowth
