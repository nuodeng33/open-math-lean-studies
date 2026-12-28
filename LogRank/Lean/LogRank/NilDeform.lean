module

public import LogRank.NilCombine

/-! At zero scale the square is invisible. At every positive scale the fitted values are the full monomial. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}


open MvPolynomial
variable [DecidableEq Z]
open Jet Matrix

variable [Fintype Z]
theorem generate_path (j s : ℕ) (hs : 2 ≤ s) (S : Finset Z) (hS : S.card = 2^j)
    (hd : 2^j ≤ d) :
    ∃ f : ℝ → Key Z d → ℝ, PathFit d (2^j) S f ∧ reduce (j+s-1) (ordinary (f 0)) ^ s = 0 := by
  induction j generalizing s S with
  | zero =>
    obtain ⟨i,rfl⟩ := card_eq_one.mp (show S.card = 1 from hS)
    obtain ⟨f,hf,he⟩ := atom_path hd i
    refine ⟨f,hf,?_⟩
    rw [he,Nat.zero_add]
    have he := atom_power i (s-1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ s)] at he
  | succ j ih =>
    rw [pow_succ,Nat.mul_two] at hd hS ⊢
    obtain ⟨A,ha,hA⟩ := exists_subset_card_eq (by omega : 2^j ≤ S.card)
    let B := S \ A
    have hB : B.card = 2^j := by unfold B; rw [card_sdiff_of_subset ha]; omega
    obtain ⟨P,hP,hp⟩ := ih (s+1) (by omega) A hA (by omega)
    obtain ⟨Q,hQ,hq⟩ := ih (s+1) (by omega) B hB (by omega)
    obtain ⟨t,_,ht,he⟩ := root hs
    have hx (x : Z → ℝ) : (∏ i ∈ S, x i) = (∏ i ∈ A, x i) * ∏ i ∈ B, x i := by
      rw [mul_comm]
      exact (prod_sdiff ha).symm
    refine ⟨combine (2^j) t P Q,combine_fits hP hQ hd hA hB hx ht,?_⟩
    rw [combine_at_zero hP hQ hd (Nat.two_pow_pos _) t,reduce_join,show j+1+s-1 = j+(s+1)-1 by omega]
    exact join_vanishes _ he hp hq

end LogRank.NilTest
