module

public import WitnessSampling.Penalty

@[expose] public section
namespace MultiplicationBudget.WitnessSampling
open WitnessRows Finset
noncomputable section

open scoped BigOperators Pointwise
variable {A D : Finset ℤ} {h R : ℕ} {w : Quad} {i j k : Fin h}

def survives (A : Finset ℤ) (R : ℕ) (p : Edge h) (w : Quad) (f : Draw h D) :=
  ((f p.1).val = w.2.1 ∧ (f p.2).val = w.2.2) ∧
    ∀ q : Edge h, outside p q → (f q.1).val ∉ avoid A D R w.1 (f q.2).val

instance (A : Finset ℤ) (R : ℕ) (p : Edge h) (w : Quad) (f : Draw h D) :
    Decidable (survives A R p w f) := by unfold survives;infer_instance

def reward (A : Finset ℤ) (R : ℕ) (p : Edge h) (w : Quad) (f : Draw h D) : ℝ :=
  if survives A R p w f then 1 else 0

lemma reward_bound (A : Finset ℤ) (R : ℕ) (p : Edge h) (w : Quad) (f : Draw h D) :
    weight p w f - (∑ q, penalty A R p w f q) ≤ reward A R p w f := by
  have pos : 0 ≤ ∑ q, penalty A R p w f q := sum_nonneg fun _ _ => penalty_nonneg ..
  by_cases hw : (f p.1).val = w.2.1 ∧ (f p.2).val = w.2.2
  · have active : weight p w f = 1 := by simp [weight,hit,hw.1,hw.2]
    rw [reward,active]
    split
    · exact sub_le_self _ pos
    next no =>
      obtain ⟨q,free,hit⟩ : ∃ q : Edge h, outside p q ∧
          (f q.1).val ∈ avoid A D R w.1 (f q.2).val := by
        by_contra! bad
        exact no ⟨hw,bad⟩
      have le := single_le_sum (f := penalty A R p w f) (fun _ _ => penalty_nonneg ..) (mem_univ q)
      have eq : penalty A R p w f q = 1 := by simp [penalty,free,active,member,hit]
      rw [eq] at le
      linarith only [le]
  have no : ¬survives A R p w f := fun hs => hw hs.1
  rw [reward,ite_eq_right no]
  have zero : weight p w f = 0 := by
    rcases not_and_or.mp hw with a|b
    · simp [weight,hit,a]
    simp [weight,hit,b]
  linarith only [zero,pos]

lemma loss [Nonempty D] (A : Finset ℤ) (R : ℕ) (p : Edge h) (w : Quad)
    (small : 16*h^2*R ≤ D.card) :
    (𝔼 f : Draw h D, ∑ q, penalty A R p w f q) ≤ (𝔼 f : Draw h D, weight p w f)/4 := by
  rw [expect_sum_comm]
  refine (sum_le_sum fun q _ => mean_penalty (D := D) A R p w q).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fin]
  have good : 0 < (D.card:ℝ) := by exact_mod_cast card_pos.mpr (Finset.nonempty_coe_sort.mp
    (inferInstance : Nonempty D))
  have size : 16*(h:ℝ)^2*R ≤ D.card := by exact_mod_cast small
  have frac : ((h:ℝ)*h)*(4*R/D.card) ≤ 1/4 := by
    rw [←mul_div_assoc,div_le_div_iff₀ good (by norm_num)]
    linarith only [size]
  have nn : 0 ≤ 𝔼 f : Draw h D, weight p w f := expect_nonneg fun _ _ => weight_nonneg ..
  rw [Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left frac nn]

theorem probability [Nonempty D] {p : Edge h} (ne : p.1 ≠ p.2)
    (mem : w ∈ witnesses A D R) (small : 16*h^2*R ≤ D.card) :
    3/(4*(D.card:ℝ)^2) ≤ 𝔼 f : Draw h D, reward A R p w f := by
  have bound := expect_le_expect (s := univ) (fun f (_ : f ∈ (univ : Finset (Draw h D))) =>
    reward_bound A R p w f)
  rw [expect_sub_distrib] at bound
  have low := loss A R p w small
  rw [weight_mean ne mem] at low bound
  rw [show 3/(4*(D.card:ℝ)^2) = 3*(1/(D.card:ℝ)^2)/4 by ring]
  linarith only [bound,low]

end
end MultiplicationBudget.WitnessSampling
