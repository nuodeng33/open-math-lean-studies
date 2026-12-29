module

public import LogRank.EvasiveMinor

/-! Every sufficiently expensive table has an actual square of maximum possible depth at each specified scale below a square-root threshold. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Evasive

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable [Fintype X] [Fintype Y] {f : X → Y → Bool}

theorem Avoid.bound (h : Avoid f n) (hn : 0 < n) :
    detCommComplexity f ≤ 8*height (commMatrix f).rank*(fee 8 n+height (commMatrix f).rank)+2 ∧
    detCommComplexity f ≤ 88*n*(n+1)+2 := by
  have hr := lt_of_not_ge (fun hg => big (f := f) hn hg h)
  have ht := (bounded hr.le X Y f h le_rfl).cost_le
  have hh : height (commMatrix f).rank ≤ n := by
    by_cases he : (commMatrix f).rank = 0
    · simpa [he,height] using (show 1 ≤ n from hn)
    exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow he hr)
  refine ⟨ht,ht.trans ?_⟩
  have hs : fee 8 n+height (commMatrix f).rank ≤ 11*(n+1) := by unfold fee; omega
  refine Nat.add_le_add_right ((Nat.mul_le_mul (Nat.mul_le_mul_left 8 hh) hs).trans_eq ?_) _
  ring

theorem witness (hn : 0 < n) (hd : 88*n*(n+1)+2 < detCommComplexity f) :
    ∃ (a : Fin (2^n) ↪ X) (e : Fin (2^n) ↪ Y),
      detCommComplexity (fun i j => f (a i) (e j)) = n+1 := by
  have ht : ¬ Avoid f n := fun h => hd.not_ge (h.bound hn).2
  unfold Avoid at ht
  push Not at ht
  obtain ⟨a,e,h⟩ := ht
  exact ⟨a,e,le_antisymm (upper _) h⟩

end LogRank.Evasive
