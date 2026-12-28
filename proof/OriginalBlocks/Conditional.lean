module

public import OriginalOuter.Reduction

@[expose] public section
namespace MultiplicationBudget.OriginalBlocks
open Finset
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B]

/-- A uniform point of the retained block, with all other uniform samples
fixed at c, and an actual weighted independent remainder. Summing over the
selected point costs only the interval mass, not the block's cardinality. -/
theorem single_block (x : A → ℤ) (v : B → ℝ) (y : B → ℤ) (c a : ℤ) (M : ℝ)
    (inj : Function.Injective x) (hx : ∀ i, 0 ≤ (x i:ℝ) ∧ (x i:ℝ) ≤ M)
    (hv : ∀ b, 0 ≤ v b) :
    (∑ i, ∑ b, if x i+c+y b = a then v b else 0) ≤
      WeightedSinc.intervalMass v y (((a-c:ℤ):ℝ)-M) M := by
  classical
  rw [sum_comm]
  unfold WeightedSinc.intervalMass
  apply sum_le_sum
  intro b hb
  let S : Finset A := univ.filter fun i => x i+c+y b = a
  have hone : S.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have h₁ := (mem_filter.mp hi).2
    have h₂ := (mem_filter.mp hj).2
    exact inj (by omega)
  have he : (∑ i, if x i+c+y b = a then v b else 0) = (S.card:ℝ)*v b := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
  rw [he]
  by_cases hit : (((a-c:ℤ):ℝ)-M) ≤ (y b:ℝ) ∧ (y b:ℝ) ≤ (((a-c:ℤ):ℝ)-M)+M
  · rw [ite_eq_left hit]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hone) (hv b)).trans_eq (one_mul _)
  rw [ite_eq_right hit]
  have hempty : S = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    have heq := (mem_filter.mp hi).2
    have heq' : (x i:ℝ)+(c:ℝ)+(y b:ℝ) = (a:ℝ) := by exact_mod_cast heq
    apply hit
    push_cast
    exact ⟨by linarith [(hx i).2],by linarith [(hx i).1]⟩
  simp [hempty]

/-- Uniformly averaging the retained block gives the reciprocal block
cardinality factor; the previous fixed samples may have any finite law. -/
theorem uniform_block (x : A → ℤ) (v : B → ℝ) (y : B → ℤ) (c a : ℤ) (M p : ℝ)
    (inj : Function.Injective x) (hx : ∀ i, 0 ≤ (x i:ℝ) ∧ (x i:ℝ) ≤ M)
    (hv : ∀ b, 0 ≤ v b) (hA : 0 < (Fintype.card A:ℝ))
    (cap : WeightedSinc.intervalMass v y (((a-c:ℤ):ℝ)-M) M ≤ p) :
    (∑ i, ∑ b, if x i+c+y b = a then v b else 0)/(Fintype.card A:ℝ) ≤
      p/(Fintype.card A:ℝ) :=
  div_le_div_of_nonneg_right ((single_block x v y c a M inj hx hv).trans cap) hA.le

end
end MultiplicationBudget.OriginalBlocks
