module

public import LogRank.RelayComplete

/-! Power bounds for the coordinate projections of a dense subset of a Cartesian product. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Relay

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable [Fintype X] {A : Finset (Fin n → X)}

def proj (A : Finset (Fin n → X)) (i : Fin n) := A.image fun u => u i

def small (A : Finset (Fin n → X)) (k : ℕ) :=
  univ.filter fun i => k*(proj A i).card < (k-1)*Fintype.card X

omit [Fintype X] in
theorem projected (A : Finset (Fin n → X)) :
    A.card ≤ ∏ i, (proj A i).card := by
  let f (p : A) (i) : proj A i := ⟨p.val i,mem_image_of_mem _ p.property⟩
  have hf : Function.Injective f := fun _ _ h =>
    Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  simpa only [Fintype.card_pi,Fintype.card_coe] using Fintype.card_le_of_injective f hf

theorem price (A : Finset (Fin n → X)) (k : ℕ) :
    k^(small A k).card * A.card ≤ (k-1)^(small A k).card * Fintype.card (Fin n → X) := by
  let u (c : ℕ) (i) := if i ∈ small A k then c else 1
  have he (c : ℕ) : ∏ i, u c i = c^(small A k).card := by
    unfold u
    rw [← prod_filter,show univ.filter (fun i => i ∈ small A k) = small A k by ext;simp,
      prod_const]
  have hh (i) : u k i * (proj A i).card ≤ u (k-1) i * Fintype.card X := by
    unfold u
    split_ifs with h
    · exact (mem_filter.mp h).2.le
    simp only [one_mul]
    exact card_le_univ _
  have ht := Finset.prod_le_prod (s := univ) (fun i _ => hh i)
  rw [prod_mul_distrib,prod_mul_distrib,he,he,prod_const,card_univ,Fintype.card_fin] at ht
  rw [Fintype.card_fun,Fintype.card_fin]
  exact (Nat.mul_le_mul_left _ (projected _)).trans ht

theorem max_loss {j : ℕ} (hp : 1 < k) (he : 2*(k-1)^k ≤ k^k)
    (h : k^j ≤ (k-1)^j*2^b) : j ≤ k*b := by
  by_contra! hn
  have ht : (k-1)^(k*b)*2^b ≤ k^(k*b) := by
    rw [pow_mul,pow_mul,← mul_pow,mul_comm _ 2]
    exact Nat.pow_le_pow_left he _
  have hh : (k-1)^j*2^b < k^j := by
    clear h
    induction j, hn using Nat.le_induction with
    | base =>
      rw [pow_succ,mul_right_comm,pow_succ]
      exact (Nat.mul_le_mul_right _ ht).trans_lt
        (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by omega)))
    | succ j _ ih =>
      rw [pow_succ,mul_right_comm,pow_succ]
      exact Nat.mul_lt_mul_of_lt_of_le ih (by omega) (by omega)
  exact hh.not_ge h

end LogRank.Relay
