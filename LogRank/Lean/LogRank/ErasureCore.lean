module

public import LogRank.ErasureCost

/-! One pair of nonempty input sets excludes inexpensive rank drops at all smaller densities in both orientations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Erasure

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Greedy
variable {z a s j : ℕ} {f : X → Y → Bool}

open SignTest

def Rigid [Fintype Y] (f : X → Y → Bool) (s c : ℕ) (S : Finset X) :=
  ¬ OnSide f s c S

variable [Fintype X] [Fintype Y] {S : Finset X} {T : Finset Y}

structure Core (f : X → Y → Bool) (s c : ℕ) (S : Finset X) (T : Finset Y) : Prop where
  rank : (bitMatrix f).rank ≤ s
  high : c+1 < s
  left : Rigid f s c S
  right : Rigid (Function.swap f) s c T

theorem Core.swap (h : Core f s c S T) : Core (Function.swap f) s c T S :=
  ⟨(swap_rank f).trans_le h.rank,h.high,h.right,h.left⟩

omit [Fintype X] in
theorem Rigid.nonempty (h : Rigid f s c S) : S.Nonempty :=
  by_contra fun hn => h (empty_side _ _ _ hn)

omit [Fintype X] in
theorem Rigid.inherit {A : Finset X} (h : Rigid f s c S)
    (ha : A ⊆ S) (hx : S.card ≤ 2^a*A.card) (hb : a+b ≤ c) : Rigid f s b A := by
  rintro ⟨W,hw,hu,ht⟩
  apply h
  refine ⟨W,hw.trans ha,?_,ht⟩
  apply hx.trans
  apply (Nat.mul_le_mul_left _ hu).trans
  rw [← Nat.mul_assoc,← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hb)

def cost (r c : ℕ) := height r*(c+height r)+3

theorem core (hr : (commMatrix f).rank ≤ r) (hd : cost r c < detCommComplexity f) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (l : I ↪ X) (e : J ↪ Y)
      (s : ℕ) (S : Finset I) (T : Finset J), s ≤ r ∧ Core (fun i j => f (l i) (e j)) s c S T := by
  have hn : ¬ Each f c := by
    intro hc
    have h := Each.cost hc hr (show (bitMatrix f).rank ≤ 2^height r+1 from
      hr.trans ((lt_two_height r).le.trans (Nat.le_succ _)))
    exact hd.not_ge h.cost_le
  unfold Each at hn
  dsimp only at hn
  push Not at hn
  obtain ⟨I,J,_,_,l,e,hk,hh⟩ := hn
  obtain ⟨h₁,h₂⟩ := not_or.mp hh
  obtain ⟨S,hS⟩ := not_forall.mp h₁
  obtain ⟨T,hT⟩ := not_forall.mp h₂
  exact ⟨I,J,‹_›,‹_›,l,e,_,S,T,(rank_pullInputs f l e).trans hr,le_rfl,hk,hS,hT⟩

end LogRank.Erasure
