module

public import Packing.Cascade

@[expose] public section
namespace MultiplicationBudget.Packing
open Polynomial CutRanks Variations
noncomputable section

open Finset
open scoped BigOperators

variable {N u : ℕ} [NeZero N] {ι κ : Type} [Fintype ι] [Fintype κ]
  {y : κ → ℕ} {z : ℕ → ι → ℕ}

/-- One fair choice between a uniform low pivot and a uniform pivot
from a uniform higher group. Repetitions are permitted in this law. -/
abbrev Label (u : ℕ) (κ ι : Type) := (Fin u × κ × ι) × Bool

def trial (u : ℕ) (y : κ → ℕ) (z : ℕ → ι → ℕ) (p : Label u κ ι) :=
  if p.2 then z p.1.1.val p.1.2.2 else y p.1.2.1

def jumps (y : κ → ℕ) (z : ℕ → ι → ℕ) (j : ℕ) (p : κ × ι) :=
  z j p.2 - y p.1

lemma coin_value (u : ℕ) (y : κ → ℕ) (z : ℕ → ι → ℕ) (t : ZMod N) :
    transform N (trial u y z) t =
      𝔼 j : Fin u, 𝔼 p : κ × ι, (root t ^ (z j.val p.2) + root t ^ y p.1)/2 := by
  rw [transform,avg_prod,avg_prod]
  apply Finset.expect_congr rfl
  intro j _
  apply Finset.expect_congr rfl
  intro p _
  simp only [Fintype.expect_eq_sum_div_card,Fintype.sum_bool,trial,Fintype.card_bool,
    Nat.cast_ofNat,ite_true,Bool.false_eq_true,ite_false]

lemma pair_norm (t : ZMod N) {a b : ℕ} (le : a ≤ b) :
    ‖(root t^b + root t^a)/2‖ = 1-loss (root t^(b-a)) := by
  have eq : root t^b + root t^a = root t^a*(1+root t^(b-a)) := by
    rw [mul_add,mul_one,←pow_add,Nat.add_sub_of_le le,add_comm]
  rw [eq,norm_div,norm_mul,unit_power,one_mul,loss]
  norm_num

variable [Nonempty ι] [Nonempty κ] [NeZero u]

lemma mixed_loss (t : ZMod N) (side : ∀ j < u, ∀ k i, y k ≤ z j i) :
    ‖transform N (trial u y z) t‖ ≤ 1 - 𝔼 j : Fin u, gapLoss (jumps y z j.val) t := by
  rw [coin_value]
  apply (avg_norm _).trans
  conv_rhs => lhs;rw [←Fintype.expect_const (ι := Fin u) (1:ℝ)]
  rw [←Finset.expect_sub_distrib]
  apply avg_mono
  intro j
  apply (avg_norm _).trans
  rw [gapLoss,←Fintype.expect_const (ι := κ × ι) (1:ℝ),←Finset.expect_sub_distrib]
  exact avg_mono fun p => (pair_norm t (side _ j.isLt p.1 p.2)).le

lemma low_bound (t : ZMod N) (u : ℕ) [NeZero u] (z : ℕ → ι → ℕ)
    (small : ‖transform N y t‖ ≤ 1/2) :
    ‖transform N (trial u y z) t‖ ≤ 3/4 := by
  rw [coin_value]
  apply (avg_norm _).trans
  apply avg_le
  intro j
  rw [←Finset.expect_div,Finset.expect_add_distrib]
  have lo : (𝔼 p : κ × ι, root t ^ y p.1) = transform N y t := by
    rw [avg_prod]
    simp only [Fintype.expect_const,transform]
  rw [lo,norm_div,Complex.norm_ofNat]
  have hi : ‖𝔼 p : κ × ι, root t ^ z j.val p.2‖ ≤ 1 :=
    (avg_norm _).trans (avg_le fun p => (unit_power t (z j.val p.2)).le)
  linarith only [small,hi,norm_add_le (𝔼 p : κ × ι, root t ^ z j.val p.2) (transform N y t)]

end
end MultiplicationBudget.Packing
