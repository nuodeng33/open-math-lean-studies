module

public import LogRank.EchoSelect
public import LogRank.StableSupport

/-! Choose an actual subtable with the three stability inequalities at
any requested feature degree, directly from deterministic protocol cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Braid

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Greedy Echo
variable {X Y Z I E : Type} {f : X → Y → Bool} {a b d h k m n r s t u : ℕ}
variable {W : Submodule ℝ (Y → ℝ)} {v w : Y → ℝ} {A B : Finset Y}

variable [Fintype X] [Fintype Y]

theorem select (hr : (commMatrix f).rank ≤ r)
    (hd : cutoff r (a*(2*d+1)) < detCommComplexity f) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (l : I ↪ X) (e : J ↪ Y),
      let g := fun i j => f (l i) (e j)
      Stable g d a ∧ 2 ≤ (bitMatrix g).rank := by
  by_contra hno
  have hl {I J : Type} [Fintype I] [Fintype J] (l : I ↪ X) (e : J ↪ Y)
      (h : Stable (fun i j => f (l i) (e j)) d a) :
      (bitMatrix (fun i j => f (l i) (e j))).rank ≤ 1 := by
    by_contra! he
    exact hno ⟨I,J,‹_›,‹_›,l,e,h,he⟩
  have hh : Erasure.Each f (height r*(a*(2*d+1))) := by
    intro I J _ _ l e g _
    apply direction_of_rank_blocks
    intro S T
    by_cases hs : S.Nonempty
    · by_cases ht : T.Nonempty
      · let _ := hs.to_subtype
        let _ := ht.to_subtype
        let l' := (Function.Embedding.subtype (· ∈ S)).trans l
        let e' := (Function.Embedding.subtype (· ∈ T)).trans e
        have hg : (bitMatrix (block g S T)).rank ≤ r := (rank_pullInputs f l' e').trans hr
        obtain ⟨A,B,_,_,hz,hx,hy⟩ := stable_sides (block g S T) d a
        have hm := hl ((Function.Embedding.subtype (· ∈ A)).trans l')
          ((Function.Embedding.subtype (· ∈ B)).trans e') hz
        have hp : ((bitMatrix (block g S T)).rank+1)^(a*(2*d+1)) ≤ 2^(height r*(a*(2*d+1))) := by
          rw [pow_mul 2]
          exact Nat.pow_le_pow_left ((Nat.succ_le_succ hg).trans (lt_two_height r)) _
        refine ⟨ambient A,Sparse.ambient_subset _,ambient B,Sparse.ambient_subset _,?_,?_,
          (Sparse.ambient_rank (bitMatrix g) A B).trans hm⟩
        · rw [stable_ambient_card,mul_comm]
          rw [Fintype.card_coe] at hx
          exact hx.trans (Nat.mul_le_mul_left _ hp)
        rw [stable_ambient_card,mul_comm]
        rw [Fintype.card_coe] at hy
        exact hy.trans (Nat.mul_le_mul_left _ hp)
      exact ⟨S,Subset.rfl,T,Subset.rfl,Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _),
        Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _),
        rank_constant _ (b := 0) fun _ j => (ht ⟨j.val,j.property⟩).elim⟩
    exact ⟨S,Subset.rfl,T,Subset.rfl,Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _),
      Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _),
      rank_constant _ (b := 0) fun i _ => (hs ⟨i.val,i.property⟩).elim⟩
  exact hd.not_ge (hh.cost hr (show (bitMatrix f).rank ≤ 2^height r+1 from
    hr.trans ((lt_two_height r).le.trans (Nat.le_succ _)))).cost_le

end LogRank.Braid
