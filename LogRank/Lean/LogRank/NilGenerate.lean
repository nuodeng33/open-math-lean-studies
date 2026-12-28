module

public import LogRank.NilRealize

/-! A balanced recursion on disjoint letter sets preserves the full squarefree monomial. -/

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

omit [Fintype Z] in
theorem reduce_join (s : ℕ) (t : ℝ) (P Q : MvPolynomial Z ℝ) :
    reduce s (joinPair C t P Q) =
      joinPair ((reduce s).comp C) t (reduce s P) (reduce s Q) := by
  simp only [joinPair,map_mul,map_add,RingHom.comp_apply]

theorem generate (j s : ℕ) (hs : 2 ≤ s) (S : Finset Z) (hS : S.card = 2^j)
    (hd : 2^j ≤ d) :
    ∃ P : MvPolynomial Z ℝ, Realized d (2^j) P ∧
      reduce 1 P = reduce 1 (full S) ∧ reduce (j+s-1) P ^ s = 0 := by
  induction j generalizing s S with
  | zero =>
    obtain ⟨i,rfl⟩ := card_eq_one.mp (show S.card = 1 from hS)
    refine ⟨X i,realize_X hd _,by simp [full],?_⟩
    rw [Nat.zero_add]
    have he := atom_power i (s-1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ s)] at he
  | succ j ih =>
    rw [pow_succ,Nat.mul_two] at hd hS ⊢
    obtain ⟨A,ha,hA⟩ := exists_subset_card_eq (by omega : 2^j ≤ S.card)
    let B := S \ A
    have hB : B.card = 2^j := by unfold B; rw [card_sdiff_of_subset ha]; omega
    obtain ⟨P,hP,heP,hp⟩ := ih (s+1) (by omega) A hA (by omega)
    obtain ⟨Q,hQ,heQ,hq⟩ := ih (s+1) (by omega) B hB (by omega)
    obtain ⟨t,_,ht,he⟩ := root hs
    refine ⟨joinPair C t P Q,hP.join hQ t hd,?_,?_⟩
    · have h₁ : A.Nonempty := card_pos.mp (hA.symm ▸ Nat.two_pow_pos j)
      have h₂ : B.Nonempty := card_pos.mp (hB.symm ▸ Nat.two_pow_pos j)
      rw [reduce_join,heP,heQ,join_mixed _ ht (full_square h₁) (full_square h₂),
        ← map_mul,mul_comm]
      exact congrArg (reduce 1) (prod_sdiff ha)
    rw [reduce_join,show j+1+s-1 = j+(s+1)-1 by omega]
    exact join_vanishes _ he hp hq

end LogRank.NilTest
