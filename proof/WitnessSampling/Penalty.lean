module

public import WitnessSampling.Switch

@[expose] public section
namespace MultiplicationBudget.WitnessSampling
open WitnessRows Finset
noncomputable section

open scoped BigOperators Pointwise
variable {A D : Finset ℤ} {h R : ℕ} {w : Quad} {i j k : Fin h}

def member (S : Finset ℤ) (d : ℤ) : ℝ := if d ∈ S then 1 else 0

lemma member_nonneg (S : Finset ℤ) (d : ℤ) : 0 ≤ member S d :=
  by unfold member;split <;> norm_num

lemma member_mean (D S : Finset ℤ) :
    (𝔼 z : D, member S z.val) ≤ S.card/(D.card:ℝ) := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_coe]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [member,sum_boole]
  have sub : (univ.filter fun z : D => z.val ∈ S).card ≤ S.card := by
    apply card_le_card_of_injOn Subtype.val
    · exact fun _ h => (mem_filter.mp h).2
    exact Subtype.val_injective.injOn
  exact_mod_cast sub

def outside (p q : Edge h) := q.1 ≠ p.1 ∧ q.1 ≠ p.2 ∧ q.1 ≠ q.2

instance (p q : Edge h) : Decidable (outside p q) := by unfold outside;infer_instance

def penalty (A : Finset ℤ) (R : ℕ) (p : Edge h) (w : Quad) (f : Draw h D) (q : Edge h) :=
  if outside p q then weight p w f * member (avoid A D R w.1 (f q.2).val) (f q.1).val else 0

lemma penalty_nonneg (A : Finset ℤ) (R : ℕ) (p : Edge h) (w : Quad) (f : Draw h D) (q : Edge h) :
    0 ≤ penalty A R p w f q := by
  unfold penalty
  split
  · exact mul_nonneg (weight_nonneg ..) (member_nonneg ..)
  exact le_rfl

lemma switch_penalty [Nonempty D] (A : Finset ℤ) (R : ℕ) (p : Edge h) (w : Quad) (f : Draw h D)
    (q : Edge h) :
    (𝔼 z : D, penalty A R p w (Function.update f q.1 z) q) ≤
      weight p w f * (4*R/(D.card:ℝ)) := by
  by_cases hq : outside p q
  · have use : (𝔼 z : D, member (avoid A D R w.1 (f q.2).val) z.val) ≤
        4*R/(D.card:ℝ) := by
      apply (member_mean _ _).trans
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast avoid_card A D R w.1 (f q.2).val
    simp only [penalty,ite_eq_left hq,weight,Function.update_of_ne hq.1.symm,
      Function.update_of_ne hq.2.1.symm,Function.update_of_ne hq.2.2.symm,
      Function.update_self,←mul_expect]
    exact mul_le_mul_of_nonneg_left use (weight_nonneg p w f)
  simp only [penalty,ite_eq_right hq,Fintype.expect_const]
  exact mul_nonneg (weight_nonneg ..) (div_nonneg (by positivity) (by positivity))

lemma mean_penalty [Nonempty D] (A : Finset ℤ) (R : ℕ) (p : Edge h) (w : Quad)
    (q : Edge h) :
    (𝔼 f : Draw h D, penalty A R p w f q) ≤
      (𝔼 f : Draw h D, weight p w f) * (4*R/(D.card:ℝ)) := by
  rw [resample q.1,expect_mul]
  exact expect_le_expect fun _ _ => switch_penalty ..

end
end MultiplicationBudget.WitnessSampling
