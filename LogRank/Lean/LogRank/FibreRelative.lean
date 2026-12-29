module

public import LogRank.FibreExponents

/-! Every Boolean table has an extension test at polynomial rank with only logarithmic loss in communication. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fibre

open Finset Matrix Module Switchboard Axis LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q u a b c d h k m n r p : ℕ}


def Tough [Fintype Y] (F : X → Y → Bool) (n s d : ℕ) : Prop :=
  ∀ {A B I : Type} [Fintype A] [Fintype B] [Fintype I] [Nonempty I]
    (M : A → B → Bool) (ℓ : X → A) (e : Y → B) (T : I → B → B),
    Common T → (∀ x y, M (ℓ x) (e y) = F x y) →
    ((commMatrix M).rank - (commMatrix F).rank)^(n+3) ≤ (commMatrix F).rank^n →
    2^s * (univ.filter fun i => detCommComplexity (Translates.change (T i) M) < d).card <
      2*Fintype.card I

theorem tough [Fintype X] [Fintype Y] (f : X → Y → Bool)
    (hr : (commMatrix f).rank ≤ r) (n : ℕ) :
    Tough (bundle (count r) (slots r n) f) n (count r)
      (detCommComplexity f - linearPrice r n) := by
  intro A B I _ _ _ _ M l e T ht he ha
  have hs := fits (Nat.two_pow_pos _) ha (bound_rank f n hr)
  let V := univ.filter fun i => detCommComplexity (Translates.change (T i) M) <
    detCommComplexity f - linearPrice r n
  by_contra! hn
  have hp : V.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left
    (lt_of_lt_of_le (Nat.mul_pos (by decide) Fintype.card_pos) hn))
  obtain ⟨i,h⟩ := hp
  have hi := (mem_filter.mp h).2
  have hc (i) (h : i ∈ V) :
      detCommComplexity (Translates.change (T i) M) ≤ detCommComplexity f - linearPrice r n - 1 :=
    Nat.le_sub_one_of_lt (mem_filter.mp h).2
  have hb := recover he hs ht hn (by omega) hc
  have hd : extraCost (commMatrix f).rank (count r) (slots r n) ≤ linearPrice r n := by
    apply le_trans _ (length_cost r n)
    unfold extraCost
    have := height_mono hr
    omega
  omega

theorem all_tables [Fintype X] [Fintype Y] (f : X → Y → Bool)
    (hr : (commMatrix f).rank = r) (n : ℕ) :
    ∃ (U V : Type) (_ : Fintype U) (_ : Fintype V) (F : U → V → Bool),
      r ≤ (commMatrix F).rank ∧ (commMatrix F).rank ≤ count r^(n+3) ∧
      detCommComplexity f ≤ detCommComplexity F ∧
      detCommComplexity F ≤ detCommComplexity f + linearPrice r n ∧
      Tough F n (count r) (detCommComplexity f - linearPrice r n) := by
  have hs : 0 < count r := Nat.two_pow_pos _
  have hq : 0 < slots r n := by unfold slots; positivity
  refine ⟨_,_,inferInstance,inferInstance,bundle (count r) (slots r n) f,
    hr.ge.trans (rank_floor hs hq f),bound_rank f n hr.le,depth_floor f hs hq,
    (depth_upper (f := f) _ _ hq).trans ?_,tough f hr.le n⟩
  have hx := length_cost r n
  unfold extraCost indexCost at hx
  omega

end LogRank.Fibre
