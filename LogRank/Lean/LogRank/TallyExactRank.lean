module

public import LogRank.TallyDiag
public import LogRank.EitherMenu
public import LogRank.EvasiveStep

/-! An interval of ranks admitting maximum cost, and transfer of a saving at a single rank down to all lower ranks. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tally

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


variable [Fintype X] [Fintype Y] {f : X → Y → Bool} {a : Bool}

/-- The padded square need not be an original restriction when
the prescribed rank is strictly above the rank of f. -/
theorem interval (hn : 0 < n) (ha : ¬ Covers f a (2^(4*n+6)))
    (hr : (commMatrix f).rank ≤ r) (hm : r ≤ 2^n) :
    ∃ F : Fin (2^n) → Fin (2^n) → Bool, (commMatrix F).rank = r ∧
      detCommComplexity F = n+1 := by
  let k := r - (commMatrix f).rank
  have he : (commMatrix (append f k)).rank = r :=
    (append_rank f k).trans (Nat.add_sub_of_le hr)
  have hg : ¬ Covers (append f k) a (2^(4*n+6)) :=
    fun h => ha (h.pullInputs Sum.inl Sum.inl)
  obtain ⟨l,e,hc,hd⟩ := witness hn hg
  rw [he,min_eq_right hm] at hc
  exact ⟨_,hc,hd⟩

theorem savings (hn : 0 < n) (hm : r ≤ 2^n) (hs : Evasive.Saves r n)
    (hr : (commMatrix f).rank ≤ r) (a : Bool) :
    Covers f a (2^(4*n+6)) := by
  by_contra ha
  obtain ⟨F,hc,hd⟩ := interval hn ha hr hm
  exact Nat.not_succ_le_self _ (hd.symm.trans_le (hs F hc))

theorem avoids (hn : 0 < n) (h : Evasive.Avoid f n) (a : Bool) :
    Covers f a (2^(4*n+6)) := by
  by_contra ha
  obtain ⟨l,e,_,he⟩ := witness hn ha
  exact Nat.not_succ_le_self _ (he.symm.trans_le (h l e))

theorem savings_menu (hn : 0 < n) (hm : r ≤ 2^n) (hs : Evasive.Saves r n)
    (hr : (commMatrix f).rank ≤ r) (a : Bool) :
    MenuBound f a (2^(4*n+6)) :=
  (covers_iff_menu _ _ (Nat.two_pow_pos _)).mp (savings hn hm hs hr a)

/-- Only one exact rank and one length are tested. The conclusion
applies at all lower ranks and all input lengths. -/
theorem downward (hn : 0 < n) (hm : r ≤ 2^n) (hs : Evasive.Saves r n)
    (hr : (commMatrix f).rank ≤ r) :
    Computes f ((4*n+8)*height (commMatrix f).rank+2) := by
  have ht := Panels.one_cover (savings hn hm hs hr false)
  rw [matrix_eq]
  exact ht

theorem menus (hn : 0 < n) (h : Evasive.Avoid f n) (a : Bool) :
    MenuBound f a (2^(4*n+6)) :=
  (covers_iff_menu _ _ (Nat.two_pow_pos _)).mp (avoids hn h a)

theorem cost (hn : 0 < n) (h : Evasive.Avoid f n) :
    detCommComplexity f ≤ (4*n+8)*height (commMatrix f).rank+2 := by
  rw [matrix_eq]
  exact (Panels.one_cover (avoids hn h false)).cost_le

end LogRank.Tally
