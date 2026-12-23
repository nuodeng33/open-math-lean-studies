module

public import MinimumSample.Insertion

@[expose] public section
namespace MultiplicationBudget.MinimumSample
open FrequencyPacking DiscreteFourier Finset MeasureTheory
noncomputable section

open scoped BigOperators
variable {A : Type} [Fintype A] {x : A → ℕ} {w : ℕ → ℝ} {k n : ℕ} {t : ℝ}
variable {B : Type} [Fintype B] {y : B → ℤ} {a : ℤ}


omit [Fintype B] in
lemma point [NeZero n] (inj : Function.Injective x) (y : B → ℤ)
    (k : Fin (n+1)) (p : Fin n → A) (a : ℤ) (b : B) :
    (𝔼 i, score x y a k (insert k p i) b) ≤
      (if |((y b-(a-samples (cast x) n p):ℤ):ℝ)| ≤ (least x p:ℝ)
       then (1:ℝ) else 0)/(Fintype.card A:ℝ) := by
  classical
  let S := univ.filter fun i => doneAt x y a k (insert k p i) b
  have one : S.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have left := (required (mem_filter.mp hi).2).2
    have right := (required (mem_filter.mp hj).2).2
    exact inj (Int.ofNat_inj.mp (add_right_cancel (left.trans right.symm)))
  rw [Fintype.expect_eq_sum_div_card]
  unfold score
  rw [Finset.sum_boole]
  apply div_le_div_of_nonneg_right _ (by positivity)
  split
  · exact_mod_cast one
  next far =>
    have empty : S = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨lo,eq⟩ := required (mem_filter.mp hi).2
      have form : y b-(a-samples (cast x) n p) = -(x i:ℤ) := by omega
      apply far
      rw [form,Int.cast_neg,abs_neg]
      push_cast
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast lo
    exact_mod_cast (show S.card ≤ 0 by simp [empty])

lemma conditional [NeZero n] (inj : Function.Injective x) (y : B → ℤ)
    (k : Fin (n+1)) (p : Fin n → A) (a : ℤ) :
    (𝔼 i, 𝔼 b, score x y a k (insert k p i) b) ≤
      mass y (a-samples (cast x) n p) (least x p) / (Fintype.card A:ℝ) := by
  rw [Finset.expect_comm]
  apply le_trans (mean_mono fun b => point inj y k p a b)
  rw [mass]
  simp only [div_eq_mul_inv,←Finset.expect_mul,le_refl]

lemma average_insert (k : Fin (n+1)) (φ : (Fin (n+1) → A) → ℝ) :
    (𝔼 f, φ f) = 𝔼 p : Fin n → A, 𝔼 i, φ (insert k p i) := by
  have eq := Fintype.expect_equiv (Fin.insertNthEquiv (fun _ => A) k)
    (fun p => φ (insert k p.2 p.1)) φ (fun _ => rfl)
  rw [←eq,prod_mean,Finset.expect_comm]

end
end MultiplicationBudget.MinimumSample
