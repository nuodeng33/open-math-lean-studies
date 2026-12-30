module

public import LogRank.PledgeAgrees

/-! All adjacent pairs varying one chosen bit have the same
slope across all columns whose joint label values have witnesses. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Pledge

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Echo Braid Latch Glide Literals Oracle
variable {X Y I J : Type} {f : X → Y → Bool} {a d h k m n r s t u R : ℕ}
variable {l : Fin r ↪ X} {C : I → Y → Bool} {g : Y → Bool} {D : Finset (Finset Y)}
variable {i : Fin r} {j z : J}

variable [Fintype Y] {T : Chart J r k} {L : J → Y → Bool} {E : Finset Y}

theorem matched (hl : Locked f D l (4*k) n) (ht : 4*k+1 ≤ r)
    (hg : affine f g) (hh : TrueOn f l T L E g) (he : n*E.card ≤ Fintype.card Y) :
    Matched T L (GoodAt D L) := by
  intro i j z j' z' y y' hx hx' hy hy'
  let U (j z : J) := (T.use j).erase i ∪ (T.use z).erase i
  let S := U j z ∪ U j' z'
  have hu (j z : J) : (U j z).card ≤ 2*k := by
    rw [two_mul]
    exact (card_union_le ..).trans (Nat.add_le_add ((card_erase_le ..).trans (T.short j))
      ((card_erase_le ..).trans (T.short z)))
  have hs : S.card ≤ 4*k :=
    (card_union_le ..).trans ((Nat.add_le_add (hu j z) (hu j' z')).trans (by omega))
  obtain ⟨A,hA,b,ha⟩ := strip hh he (S:=S)
    (subset_union_left.trans subset_union_left) (subset_union_right.trans subset_union_left) hy hx
  obtain ⟨B,hB,c,hb⟩ := strip hh he (S:=S)
    (subset_union_left.trans subset_union_right) (subset_union_right.trans subset_union_right) hy' hx'
  exact slopes hl ht hs (by simp [S,U]) hA hB hg ha hb

theorem hits (hl : Locked f D l (4*k) n) (ht : 4*k+1 ≤ r) (hd : D.Nonempty)
    (he : n*E.card ≤ Fintype.card Y) (S : Finset (Fin r)) (hs : S.card ≤ 2*k)
    (b : Fin r → Bool) :
    ∃ y ∉ E, ∀ j ∈ S, f (l j) y = b j := by
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card
    (show S.card < (univ : Finset (Fin r)).card by
      rw [card_univ,Fintype.card_fin];omega)
  obtain ⟨A,hA⟩ := hd
  by_contra! hn
  have ha (s : ℝ) : Agrees f (l i) (given f l A S b) n 0 s := by
    refine ⟨0,le_trans ?_ he⟩
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro y hy
    by_contra h
    obtain ⟨j,hj,hj'⟩ := hn y h
    exact hj' ((mem_filter.mp (mem_filter.mp hy).1).2 j hj)
  exact zero_ne_one (slopes hl ht (hs.trans (by omega)) hi hA hA ((forms f 1).zero_mem)
    (ha 0) (ha 1))

end LogRank.Pledge
