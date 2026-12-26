module

public import Pools.Refresh

@[expose] public section
namespace MultiplicationBudget.Pools
open Packing Finset
open scoped BigOperators
noncomputable section

variable {J T : Type} [DecidableEq J] [DecidableEq T] [Fintype T] [Nonempty T]
  {A : Finset J} {j : J} {z : ℝ}

def excess (A : Finset J) (p : J → T) := A.card-(A.image p).card

omit [Fintype T] [Nonempty T] in
lemma step (hj : j ∉ A) (p : J → T) (x : T) :
    excess (insert j A) (Function.update p j x) =
      excess A p + if x ∈ A.image p then 1 else 0 := by
  have same : A.image (Function.update p j x) = A.image p := by
    apply Finset.image_congr
    intro i hi
    exact Function.update_of_ne (by rintro rfl;contradiction) _ _
  rw [excess,excess,image_insert,Function.update_self,same,card_insert_of_notMem hj]
  have le : (A.image p).card ≤ A.card := card_image_le
  split
  next hit => rw [insert_eq_of_mem hit];omega
  next miss => rw [card_insert_of_notMem miss];omega

lemma local_cost (S : Finset T) (hz : 0 ≤ z) {n : ℕ} (le : S.card ≤ n) :
    (𝔼 x : T, z^(if x ∈ S then 1 else 0 : ℕ)) ≤ 1 + z*n/(Fintype.card T:ℝ) := by
  have cmp (x : T) :
      z^(if x ∈ S then 1 else 0 : ℕ) ≤ 1+z*(if x ∈ S then (1:ℝ) else 0) := by
    split <;> simp
  apply (avg_mono cmp).trans
  rw [Finset.expect_add_distrib,Fintype.expect_const,←Finset.mul_expect,
    Fintype.expect_eq_sum_div_card,Finset.sum_boole,Finset.filter_mem_eq_inter,
    Finset.univ_inter,←mul_div_assoc]
  exact add_le_add_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast le) hz) (by positivity)) _

variable [Fintype J]

lemma moment_step (hj : j ∉ A) (hz : 0 ≤ z) (p : J → T) :
    (𝔼 x : T, z^excess (insert j A) (Function.update p j x)) ≤
      z^excess A p*(1+z*Fintype.card J/(Fintype.card T:ℝ)) := by
  simp_rw [step hj,pow_add]
  rw [←Finset.mul_expect]
  exact mul_le_mul_of_nonneg_left
    (local_cost _ hz (card_image_le.trans (Finset.card_le_univ _))) (by positivity)

theorem partial_moment (hz : 0 ≤ z) (A : Finset J) :
    (𝔼 p : J → T, z^excess A p) ≤ (1+z*Fintype.card J/(Fintype.card T:ℝ))^A.card := by
  induction A using Finset.induction_on with
  | empty => simp [excess]
  | @insert j A fresh ih =>
    rw [refresh_one (T := fun _ => T) j,card_insert_of_notMem fresh,pow_succ]
    apply (avg_mono (moment_step fresh hz)).trans
    rw [←Finset.expect_mul]
    exact mul_le_mul_of_nonneg_right ih (by positivity)

theorem moment (hz : 0 ≤ z) :
    (𝔼 p : J → T, z^loss p) ≤ (1+z*Fintype.card J/(Fintype.card T:ℝ))^Fintype.card J := by
  simpa only [loss,excess,card_univ] using partial_moment (J := J) (T := T) hz Finset.univ

end
end MultiplicationBudget.Pools
