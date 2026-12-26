module

public import Packing.Atom

@[expose] public section
namespace MultiplicationBudget.Packing
open Polynomial CutRanks Variations
noncomputable section

open Finset
open scoped BigOperators

variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {u : ℕ} {x : ι → ℕ} {y : κ → ℕ} {z : ℕ → ι → ℕ}

lemma atomic (inj : Function.Injective x) (a : ℕ) : atom x a ≤ 1/(Fintype.card ι:ℝ) := by
  have le : (univ.filter fun i => x i = a).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    exact fun _ hi _ hj => inj ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  rw [atom,Fintype.expect_eq_sum_div_card,Finset.sum_boole]
  exact div_le_div_of_nonneg_right (by exact_mod_cast le) (by positivity)

variable [Nonempty ι] [Nonempty κ] [NeZero u]

lemma atom_trial (u : ℕ) [NeZero u] (y : κ → ℕ) (z : ℕ → ι → ℕ) (a : ℕ) :
    atom (trial u y z) a =
      (atom (fun p : Fin u × ι => z p.1.val p.2) a + atom y a)/2 := by
  let high (p : Fin u × κ × ι) : ℝ := if z p.1.val p.2.2=a then 1 else 0
  let low (p : Fin u × κ × ι) : ℝ := if y p.2.1=a then 1 else 0
  have up : (𝔼 p, high p) = atom (fun p : Fin u × ι => z p.1.val p.2) a := by
    rw [avg_prod,atom,avg_prod]
    apply Finset.expect_congr rfl
    intro j _
    rw [avg_prod]
    exact Fintype.expect_const (ι := κ)
      (𝔼 i : ι, if z j.val i = a then (1:ℝ) else 0)
  have down : (𝔼 p, low p) = atom y a := by
    rw [avg_prod]
    refine Eq.trans ?_ (Fintype.expect_const (ι := Fin u) (atom y a))
    apply Finset.expect_congr rfl
    intro j _
    rw [avg_prod,atom]
    apply Finset.expect_congr rfl
    intro k _
    exact Fintype.expect_const (ι := ι) (if y k=a then (1:ℝ) else 0)
  rw [←up,←down,←Finset.expect_add_distrib,Finset.expect_div,atom,avg_prod]
  apply Finset.expect_congr rfl
  intro p _
  simp only [Fintype.expect_eq_sum_div_card,Fintype.sum_bool,trial,Fintype.card_bool,
    Nat.cast_ofNat,ite_true,Bool.false_eq_true,ite_false,high,low]

theorem trial_small (first : Function.Injective y)
    (later : Function.Injective (fun p : Fin u × ι => z p.1.val p.2)) (a : ℕ) :
    atom (trial u y z) a ≤ (1/((u:ℝ)*Fintype.card ι)+1/(Fintype.card κ:ℝ))/2 := by
  have upper := atomic later a
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at upper
  rw [atom_trial]
  exact div_le_div_of_nonneg_right (add_le_add upper (atomic first a)) (by norm_num)

end
end MultiplicationBudget.Packing
