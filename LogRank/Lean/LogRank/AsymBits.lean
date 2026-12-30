module

public import LogRank.AsymBitsBlocks

/-! Rank descent for asymmetric monochromatic rectangles. Every
continuation is an ordinary binary protocol. There is no restriction
on the number or order of changes of speaker. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Asym

open Finset LogRankConjecture
open scoped Classical
variable {X Y I : Type} {a b c d t k h q r B : ℕ} {f : X → Y → Bool}

variable [Fintype X] [Fintype Y]

theorem Blocks.bits (h : Blocks b B r) (t : ℕ) (hr : (commMatrix f).rank ≤ r)
    (ht : (commMatrix f).rank ≤ 2^t+1) :
    Within f (t*(b+height r)+2) (t*(B+height r)+1) := by
  induction t generalizing f with
  | zero =>
    rw [zero_mul,zero_add,zero_mul,zero_add]
    exact direct ht
  | succ t ih =>
    rw [pow_succ] at ht
    let q := min r (2^t+1)
    have hs : ((commMatrix f).rank+1)/2 ≤ q := by unfold q; omega
    have step (g : X → Y → Bool) (hg : (commMatrix g).rank ≤ q) :
        Within g (t*(b+height r)+2) (t*(B+height r)+1) :=
      ih (hg.trans (min_le_left _ _)) (hg.trans (min_le_right _ _))
    rw [Nat.succ_mul,Nat.succ_mul]
    rcases h.direction hr hs with ha|hb
    · exact (ha.left hr step).mono (by omega) (by omega)
    have hr' : (commMatrix (Function.swap f)).rank ≤ r := by
      change (commMatrix f).transpose.rank ≤ _
      rwa [Matrix.rank_transpose]
    have step' (g : Y → X → Bool) (hg : (commMatrix g).rank ≤ q) :
        Within g (t*(B+height r)+1) (t*(b+height r)+2) := by
      have hg' : (commMatrix (Function.swap g)).rank ≤ q := by
        change (commMatrix g).transpose.rank ≤ _
        rwa [Matrix.rank_transpose]
      exact (step _ hg').swap
    exact (hb.left hr' step').swap.mono (by omega) (by omega)

/-- The two bounds hold for the same tree, including the final answer
bit. Either domain may be empty. -/
theorem Blocks.protocol (h : Blocks b B r) {X Y : Type} [Fintype X] [Fintype Y]
    {f : X → Y → Bool} (hr : (commMatrix f).rank ≤ r) :
    ∃ P : Protocol X Y, P.eval = f ∧
      sent false P ≤ height r*(b+height r)+2 ∧
      sent true P ≤ height r*(B+height r)+1 ∧
      P.depth ≤ sent false P + sent true P := by
  obtain ⟨P,he,h₁,h₂⟩ := h.bits (height r) hr
    (hr.trans ((lt_two_height r).le.trans (Nat.le_succ _)))
  exact ⟨P,he,h₁,h₂,depth_le P⟩

end LogRank.Asym
