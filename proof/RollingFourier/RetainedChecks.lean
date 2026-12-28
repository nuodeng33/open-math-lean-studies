module
public import RollingFourier.MergeChecks

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset OriginalOuter
noncomputable section
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]

/-- Domination of a nonnegative observable when passing from the iid
proposal prefix to its accepted sublist. Applies equally to all repeated
values. This is the exact 1+Z/W conversion for the merge check. -/
theorem retained_expectation (S : Finset A) (hp : 0 < S.card)
    (Z : ℕ) (hT : Fintype.card A = S.card+Z)
    (f : A → ℝ) (hf : ∀ a, 0 ≤ f a) :
    (∑ a, retainedWeight S a*f a) ≤ (1+(Z:ℝ)/S.card) *
      (∑ a, (prefixWeight : A → ℝ) a*f a) := by
  have hC : (Fintype.card A:ℝ)/S.card = 1+(Z:ℝ)/S.card := by
    rw [hT,Nat.cast_add,add_div]
    have h : (S.card:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    rw [div_self h]
  rw [← hC,mul_sum]
  apply sum_le_sum
  intro i _
  exact (mul_le_mul_of_nonneg_right (retained_pointwise S hp i) (hf i)).trans_eq (by ring)

/-- In particular, retained self-convolution weights are dominated by
(1+Z/W)²; the proof applies on the pair index set itself instead of
silently reinterpreting accepted proposals as iid. -/
theorem retained_pair_expectation (S : Finset A) (hp : 0 < S.card)
    (Z : ℕ) (hT : Fintype.card A = S.card+Z)
    (f : A × A → ℝ) (hf : ∀ a, 0 ≤ f a) :
    (∑ a : A × A, prodWeight (retainedWeight S) (retainedWeight S) a*f a) ≤
      (1+(Z:ℝ)/S.card)^2 *
        (∑ a : A × A, prodWeight (prefixWeight : A → ℝ) prefixWeight a*f a) := by
  have hC : (Fintype.card A:ℝ)/S.card = 1+(Z:ℝ)/S.card := by
    rw [hT,Nat.cast_add,add_div]
    have h : (S.card:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    rw [div_self h]
  rw [← hC,mul_sum]
  apply sum_le_sum
  intro i _
  have hp' : prodWeight (retainedWeight S) (retainedWeight S) i ≤
      ((Fintype.card A:ℝ)/S.card)^2 * prodWeight prefixWeight prefixWeight i := by
    unfold prodWeight
    calc
      _ ≤ (((Fintype.card A:ℝ)/S.card)*prefixWeight i.1)*
          (((Fintype.card A:ℝ)/S.card)*prefixWeight i.2) :=
          mul_le_mul (retained_pointwise S hp i.1) (retained_pointwise S hp i.2)
            (retained_nonneg S i.2) (by positivity [prefix_nonneg i.1])
      _ = _ := by ring
  exact (mul_le_mul_of_nonneg_right hp' (hf i)).trans_eq (by ring)

end
end MultiplicationBudget.RollingFourier
