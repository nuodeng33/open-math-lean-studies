module

public import DiscreteFourier.Main

@[expose] public section
namespace MultiplicationBudget.MinimumSample
open FrequencyPacking DiscreteFourier Finset MeasureTheory
noncomputable section

open scoped BigOperators
variable {A : Type} [Fintype A] {x : A → ℕ} {w : ℕ → ℝ} {k n : ℕ} {t : ℝ}

lemma step {p a b : ℝ} (pa : 0 ≤ a) (pb : 0 ≤ b) (pap : a ≤ p)
    (bound : b^2*p ≤ 1) :
    b*(p-a) ≤ 2*(Real.sqrt p-Real.sqrt a) := by
  have pp := pa.trans pap
  have m := Real.sqrt_le_sqrt pap
  have small : b*Real.sqrt p ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) zero_le_one
    rw [mul_pow,Real.sq_sqrt pp,one_pow]
    exact bound
  have both : b*(Real.sqrt p+Real.sqrt a) ≤ 2 :=
    by linarith only [small,mul_le_mul_of_nonneg_left m pb]
  have le := mul_le_mul_of_nonneg_right both (sub_nonneg.mpr m)
  linarith only [le,congrArg (b * ·) (Real.sq_sqrt pp),congrArg (b * ·) (Real.sq_sqrt pa)]

def tail (x : A → ℕ) (z : ℕ) := 𝔼 i, if z ≤ x i then (1:ℝ) else 0

theorem subtotal (x : A → ℕ) (w : ℕ → ℝ) (pos : ∀ z, 0 ≤ w z)
    (bound : ∀ i, w (x i)^2 * tail x (x i) ≤ 1) (S : Finset A) :
    (∑ i ∈ S, w (x i))/(Fintype.card A:ℝ) ≤
      2*Real.sqrt ((S.card:ℝ)/Fintype.card A) := by
  classical
  induction S using Finset.induction_on_min_value x with
  | empty => simp
  | insert i S out order ih =>
    let N := (Fintype.card A:ℝ)
    have sub : insert i S ⊆ univ.filter (fun j => x i ≤ x j) := by
      intro j hj
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases mem_insert.mp hj with rfl|hj
      · exact le_rfl
      exact order j hj
    have ub : ((insert i S).card:ℝ)/N ≤ tail x (x i) := by
      rw [tail,Fintype.expect_eq_sum_div_card,Finset.sum_boole]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) (by positivity)
    have le : (S.card:ℝ)/N ≤ ((insert i S).card:ℝ)/N :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (subset_insert ..)))
        (Nat.cast_nonneg _)
    have paid := step (by unfold N;positivity) (pos (x i)) le
      ((mul_le_mul_of_nonneg_left ub (sq_nonneg _)).trans (bound i))
    rw [sum_insert out,add_div]
    have eq : ((insert i S).card:ℝ)/N-(S.card:ℝ)/N = 1/N := by
      rw [←sub_div,card_insert_of_notMem out,Nat.cast_add,Nat.cast_one,add_sub_cancel_left]
    rw [eq,mul_one_div] at paid
    unfold N at paid
    linarith only [paid,ih]

theorem expected [Nonempty A] (x : A → ℕ) (w : ℕ → ℝ) (pos : ∀ z, 0 ≤ w z)
    (bound : ∀ i, w (x i)^2 * tail x (x i) ≤ 1) :
    (𝔼 i, w (x i)) ≤ 2 := by
  have le := subtotal x w pos bound univ
  rw [card_univ,div_self (by positivity),Real.sqrt_one,mul_one] at le
  exact (Fintype.expect_eq_sum_div_card _).trans_le le

end
end MultiplicationBudget.MinimumSample
