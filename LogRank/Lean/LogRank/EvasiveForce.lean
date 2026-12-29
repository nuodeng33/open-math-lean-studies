module

public import LogRank.EvasiveMax

/-! A failure to cover one whole side by hereditary low-rank strips forces a maximally expensive square inside the original table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Evasive

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


open Sparse
variable [Fintype X] [Fintype Y] {f : X → Y → Bool}

def Full (f : X → Y → Bool) (n : ℕ) :=
  ∃ (a : Fin (2^n) ↪ X) (e : Fin (2^n) ↪ Y),
    let F := fun i j => f (a i) (e j)
    (commMatrix F).rank = (commMatrix f).rank ∧ detCommComplexity F = n+1

theorem force (hr : (commMatrix f).rank = r) (hr' : 2 ≤ r) (hm : r ≤ 2^n)
    (h : ¬ Direction f (retain 8 r) (2^fee 8 n)) : Full f n := by
  obtain ⟨h₁,h₂⟩ := not_or.mp h
  obtain ⟨a,ha⟩ := list_of_failure hr hm (by decide : 0 < 8) h₁
  obtain ⟨e,he⟩ := list_of_failure (f := Function.swap f) ((swap_rank f).trans hr) hm
    (by decide : 0 < 8) h₂
  exact ⟨⟨a,ha.1.injective hr' (by decide)⟩,⟨e,he.1.injective hr' (by decide)⟩,
    (full_rank hr (a := a) (e := e) (g := 8) ha he).trans hr.symm,maximal hr ha he hr' hm⟩

theorem extract (hr : (commMatrix f).rank = r) (hr' : 2 ≤ r) (hm : r ≤ 2^n)
    (h : ∀ F : Fin (2^n) → Fin (2^n) → Bool, (commMatrix F).rank = r →
      detCommComplexity F ≤ n) :
    Direction f (retain 8 r) (2^fee 8 n) := by
  by_contra hn
  obtain ⟨a,e,ha,he⟩ := force hr hr' hm hn
  have ht := h _ (ha.trans hr)
  exact Nat.not_succ_le_self _ (he.symm.trans_le ht)

end LogRank.Evasive
