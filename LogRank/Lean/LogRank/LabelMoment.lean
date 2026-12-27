module

public import LogRank.LeafLabels

/-! The exponential moment of the number of used labels is at
most two, uniformly over all previously seen labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FourTree

open Finset Grid Signal LogRank.Positive
variable {n t m q N k u : ℕ}

theorem tag_avg (h : 0 < q) (A : Finset (Fin q)) (u : ℕ) :
    avg (fun z : Fin q => if z ∈ A then (4:ℝ)^u else 1) ≤ 1 + 4^u*A.card/q := by
  have hh (z : Fin q) : (if z ∈ A then (4:ℝ)^u else 1) ≤
      1 + 4^u*(if z ∈ A then (1:ℝ) else 0) := by split <;> simp
  apply (avg_le hh).trans
  rw [avg,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,← mul_sum,sum_boole,filter_mem_eq_inter,univ_inter,add_div,div_self (by positivity)]

theorem leaf_cost (a : Rows t n q) (c : Rows m n q) (hm : m ≤ t) (ht : 0 < t)
    (hq : alphabet n t u ≤ q) (j : Leaf n) :
    avg (fun z : Fin q => if z ∈ used a c j then (4:ℝ)^u else 1) ≤
      1 + ((2:ℝ)*4^n)⁻¹ := by
  have hx := (alphabet_pos n u ht).trans_le hq
  apply (tag_avg hx (used a c j) u).trans
  apply add_le_add_right
  rw [inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have hy : (used a c j).card ≤ 2*t := (used_size a c j).trans (by omega)
  have hb : 4^u*(used a c j).card*(2*4^n) ≤ q := by
    apply le_trans _ hq
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (4^u) hy)).trans
    unfold alphabet
    exact le_of_eq (by ring)
  exact_mod_cast hb

theorem spent_moment (a : Rows t n q) (c : Rows m n q) (hm : m ≤ t) (ht : 0 < t)
    (hq : alphabet n t u ≤ q) :
    avg (fun y : Label n q => ((4:ℝ)^u)^(spent a c y).card) ≤ 2 := by
  let f (j : Leaf n) (z : Fin q) := if z ∈ used a c j then (4:ℝ)^u else 1
  have he (y : Label n q) : ((4:ℝ)^u)^(spent a c y).card = ∏ j, f j (y j) := by
    unfold f spent
    rw [← prod_filter,prod_const]
  simp only [he]
  rw [avg_pi f]
  have hp (j : Leaf n) : 0 ≤ avg (f j) :=
    div_nonneg (sum_nonneg (fun z _ => by unfold f; split <;> positivity)) (by positivity)
  apply (prod_le_prod₀ (fun j _ => hp j) (fun j _ => leaf_cost a c hm ht hq j)).trans
  rw [prod_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  apply half_power (by positivity) (by positivity)
  push_cast
  exact (mul_inv_cancel₀ (by positivity : (2:ℝ)*4^n ≠ 0)).le

end LogRank.FourTree
