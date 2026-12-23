module

public import MinimumSample.Telescoping

@[expose] public section
namespace MultiplicationBudget.MinimumSample
open FrequencyPacking DiscreteFourier Finset MeasureTheory
noncomputable section

open scoped BigOperators
variable {A : Type} [Fintype A] {x : A → ℕ} {w : ℕ → ℝ} {k n : ℕ} {t : ℝ}

def least [NeZero n] (x : A → ℕ) (p : Fin n → A) :=
  Finset.univ.inf' univ_nonempty fun i => x (p i)

omit [Fintype A] in
lemma below [NeZero n] (x : A → ℕ) (p : Fin n → A) (k : ℕ) :
    k ≤ least x p ↔ ∀ i, k ≤ x (p i) := by
  simp only [least,le_inf'_iff,mem_univ,forall_const]

omit [Fintype A] in
lemma witnessed [NeZero n] (x : A → ℕ) (p : Fin n → A) :
    ∃ i, least x p = x (p i) := by
  obtain ⟨i,_,eq⟩ := Finset.exists_mem_eq_inf' univ_nonempty (fun i => x (p i))
  exact ⟨i,eq⟩

lemma all_success {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (if ∀ i, P i then (1:ℝ) else 0) = ∏ i : α, if P i then (1:ℝ) else 0 := by
  by_cases ok : ∀ i, P i
  · simp [ok]
  rw [ite_eq_right ok]
  obtain ⟨i,no⟩ := not_forall.mp ok
  exact (Finset.prod_eq_zero (mem_univ i) (ite_eq_right no)).symm

theorem tail_least [NeZero n] (x : A → ℕ) (k : ℕ) :
    tail (least (n := n) x) k = tail x k ^ n := by
  rw [tail,tail,Finset.expect_pow,Fintype.piFinset_univ]
  apply Finset.expect_congr rfl
  intro p _
  simp_rw [below]
  have he := all_success (fun i => k ≤ x (p i))
  by_cases h : ∀ i, k ≤ x (p i)
  · rw [ite_eq_left h] at he ⊢
    exact he
  rw [ite_eq_right h] at he ⊢
  exact he

def prior (x : A → ℕ) (z : ℕ) := (univ.filter fun i => x i < z).card

lemma prior_le (x : A → ℕ) (z : ℕ) : prior x z ≤ Fintype.card A := card_le_univ _

theorem complement [Nonempty A] (x : A → ℕ) (z : ℕ) :
    tail x z = 1-(prior x z:ℝ)/Fintype.card A := by
  have eq := Finset.card_filter_add_card_filter_not (s := univ) (fun i => z ≤ x i)
  simp only [card_univ,not_le] at eq
  have count : ((univ.filter fun i => z ≤ x i).card:ℝ)+prior x z = Fintype.card A := by
    unfold prior
    exact_mod_cast eq
  rw [tail,Fintype.expect_eq_sum_div_card,Finset.sum_boole,eq_sub_iff_add_eq,
    ←add_div,count,div_self (by positivity)]

end
end MultiplicationBudget.MinimumSample
