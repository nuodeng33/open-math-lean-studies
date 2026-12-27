module

public import LogRank.CliqueTrade

/-! Use the same finite test at all nodes, but pay for sparse cleanup
at the current rank cap. Two rank halvings divide the excess by four. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grid

open Finset LogRank.Positive Correlation
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {b : Bool} {n m k D R : ℕ}

variable {s j c : ℕ}

theorem SquareAt.restrict (e : SquareAt R D n) (hs : s ≤ R) : SquareAt s D n :=
  fun g hg => e g (hg.trans hs)

def overhead (R n : ℕ) := 16*n + 4 + height R

theorem SquareAt.step (e : SquareAt R D n) (hd : 0 < D) (hn : 0 < n)
    (hs : s ≤ R) (hj : s ≤ D*4^j+1) (hc : 4 ≤ c) (next : AllBelow ((s+1)/2) c) :
    AllBelow s (overhead R n + SparsePhase.areaCost (j+1) + c) := by
  by_cases hs' : 4 ≤ s
  case neg =>
    intro X Y _ _ f hf
    exact (computes_rank_succ f).weaken (by omega)
  have h₁ : s+1 ≤ D*4^(j+1) := by
    have hpos : 0 < D*4^j := by positivity
    rw [pow_succ,← Nat.mul_assoc]
    omega
  let d := 16*n + SparsePhase.areaCost (j+1)
  have hx : AtCap s d := fun _ _ _ _ _ _ _ hf => (e.restrict hs).patch hd hn hf h₁
  have hr : StripStep s ((s+1)/2) (2^(d+4)) :=
    fun _ _ _ _ _ hf => hx.direction hs' le_rfl hf
  refine hr.compute (Nat.two_pow_pos _) ?_ next
  rw [show overhead R n + SparsePhase.areaCost (j+1) = d+4+height R from by
    unfold d overhead; omega,pow_add _ (d+4)]
  exact Nat.mul_le_mul_left _ ((Nat.succ_le_succ hs).trans (lt_two_height _))

def schedule (R n j : ℕ) :=
  depth R (16*n) + j*(2*overhead R n) + 200000*2^j

theorem SquareAt.levels (e : SquareAt R D n) (hd : 0 < D) (hn : 0 < n) (j : ℕ) :
    AllBelow (min R (D*4^j+1)) (schedule R n j) := by
  induction j with
  | zero =>
    let s := min R (D*4^0+1)
    have hr : s ≤ R := min_le_left _ _
    have ht : s ≤ 2*D := by unfold s; rw [pow_zero,Nat.mul_one]; omega
    intro X Y _ _ f hf
    apply ((e.restrict hr).direct_protocol hd hn ht X Y f hf).weaken
    apply le_trans (b := depth R (16*n))
    · unfold depth
      exact Nat.add_le_add_right
        (Nat.mul_le_mul (height_mono hr) (Nat.add_le_add_left (height_mono hr) _)) _
    unfold schedule
    omega
  | succ j ih =>
    let s := min R (D*4^(j+1)+1)
    let q := (s+1)/2
    have hR : s ≤ R := min_le_left _ _
    have hs : s ≤ D*4^(j+1)+1 := min_le_right _ _
    have hq : q ≤ s := by unfold q; omega
    have hl : (q+1)/2 ≤ min R (D*4^j+1) := by
      rw [pow_succ,← Nat.mul_assoc] at hs
      unfold q
      omega
    have hc : 4 ≤ schedule R n j := by unfold schedule depth; omega
    have hm := e.step hd hn (hq.trans hR) (hq.trans hs) hc
      (fun X Y _ _ f hf => ih X Y f (hf.trans hl))
    have ht := e.step hd hn hR hs (by omega) hm
    intro X Y _ _ f hf
    apply (ht X Y f hf).weaken
    unfold schedule SparsePhase.areaCost
    rw [Nat.succ_mul j,pow_succ _ (j+1),pow_succ _ j]
    omega

end LogRank.Grid
