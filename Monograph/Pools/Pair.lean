module

public import Pools.Layer

@[expose] public section
namespace MultiplicationBudget.Pools
open Packing Finset
open scoped BigOperators
noncomputable section

variable {A : Type} [Fintype A] [Nonempty A] {x : A → ℕ} {p b : ℝ}
  {l u : ℕ}

def ordered (a b : A) (k : Bool) := if k then b else a

def uncouple (A : Type) : (Bool → A) ≃ A × A where
  toFun q := (q false,q true)
  invFun v := ordered v.1 v.2
  left_inv q := by funext k;cases k <;>rfl
  right_inv v := rfl

omit [Nonempty A] in
lemma avg_pair (f : (Bool → A) → ℝ) :
    (𝔼 q, f q) = 𝔼 i, 𝔼 j, f (ordered i j) := by
  rw [Fintype.expect_equiv (uncouple A) f (fun z => f (ordered z.1 z.2))
    (by intro q;rw [show ordered ((uncouple A) q).1 ((uncouple A) q).2 = q from
      (uncouple A).left_inv q]),avg_prod]

omit [Nonempty A] in
lemma hits (cap : ∀ a, atom x a ≤ p) (hp : 0 ≤ p) (L : Finset ℕ) (le : L.card ≤ l) :
    (𝔼 i, if x i ∈ L then (1:ℝ) else 0) ≤ l*p := by
  have decomp (i : A) :
      (if x i ∈ L then (1:ℝ) else 0) = ∑ a ∈ L, if x i = a then (1:ℝ) else 0 := by
    rw [sum_ite_eq]
  simp_rw [decomp]
  rw [expect_sum_comm]
  apply (Finset.sum_le_sum (fun a _ => cap a)).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) hp

open Classical in
lemma admissible (cap : ∀ a, atom x a ≤ p) (hp : 0 ≤ p)
    (ok : (Bool → A) → Prop) (L : Finset ℕ) (le : L.card ≤ l)
    (right : ∀ i, x i ∉ L → ∃ U : Finset ℕ, U.card ≤ u ∧
      ∀ j, x j ∉ U → ok (ordered i j)) :
    1-((l:ℝ)+u)*p ≤ 𝔼 q, if ok q then (1:ℝ) else 0 := by
  have each (i : A) :
      1-(if x i ∈ L then (1:ℝ) else 0)-u*p ≤
        𝔼 j, if ok (ordered i j) then (1:ℝ) else 0 := by
    by_cases bad : x i ∈ L
    · rw [ite_eq_left bad,sub_self,zero_sub]
      exact (neg_nonpos.mpr (by positivity)).trans (expect_nonneg (by intros;split <;>norm_num))
    obtain ⟨U,size,good⟩ := right i bad
    rw [ite_eq_right bad,sub_zero]
    apply (sub_le_sub_left (hits cap hp U size) 1).trans
    rw [←Fintype.expect_const (ι := A) (1:ℝ),←expect_sub_distrib]
    apply avg_mono
    intro j
    simp only [Fintype.expect_const]
    by_cases no : x j ∈ U
    · rw [ite_eq_left no,sub_self];split <;>norm_num
    rw [ite_eq_right no,ite_eq_left (good j no),sub_zero]
  rw [avg_pair]
  apply le_trans _ (avg_mono each)
  rw [expect_sub_distrib,expect_sub_distrib,Fintype.expect_const,Fintype.expect_const]
  linarith only [hits cap hp L le]

lemma sufficient_pairs (cap : ∀ a, atom x a ≤ p) (hp : 0 ≤ p)
    (ok : (Bool → A) → Prop) (L : Finset ℕ) (le : L.card ≤ l)
    (right : ∀ i, x i ∉ L → ∃ U : Finset ℕ, U.card ≤ u ∧
      ∀ j, x j ∉ U → ok (ordered i j))
    (hb : 0 ≤ b) (room : 1 ≤ b*(1-((l:ℝ)+u)*p)) :
    ∃ W : Finset (Bool → A), Sufficient _ W b ∧ ∀ q ∈ W, ok q := by
  classical
  refine ⟨univ.filter ok,?_,fun _ h => (mem_filter.mp h).2⟩
  have h := room.trans (mul_le_mul_of_nonneg_left (admissible cap hp ok L le right) hb)
  rw [Fintype.expect_eq_sum_div_card,Finset.sum_boole,←mul_div_assoc,
    le_div_iff₀ (by positivity),one_mul] at h
  exact h

end
end MultiplicationBudget.Pools
