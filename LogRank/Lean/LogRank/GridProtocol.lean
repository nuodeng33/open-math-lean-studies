module

public import LogRank.GridPatch

/-! The Ramsey property on lists of one specified length suffices
for an exact protocol on the original table. Keeping that length
fixed allows the same test at all recursive calls. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grid

open Finset LogRank.Positive Correlation
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {b : Bool} {n m k D R : ℕ}

open SignTest

def stepBits (R n : ℕ) := price R n + 4

omit [Nonempty X] [Nonempty Y] in
theorem Ramsey.direction (e : Ramsey f R n) (hn : 0 < n)
    {s : ℕ} (hs : 4 ≤ s) (hc : s ≤ R) (hf : (bitMatrix f).rank ≤ s) :
    Direction f ((s+1)/2) (2^stepBits R n) := by
  apply or_iff_not_imp_left.mpr
  intro hx
  obtain ⟨A,hA⟩ := not_forall.mp hx
  have ha : A.Nonempty := by
    by_contra he
    exact hA (empty_side _ _ _ he)
  intro B
  by_cases hb : B.Nonempty
  · let _ := ha.to_subtype
    let _ := hb.to_subtype
    obtain ⟨U,V,b,hu,hv⟩ :=
      (e.pull (Subtype.val : ↥A → X) (Subtype.val : ↥B → Y)).patch (by omega) hn
        ((rank_pullInputs _ _ _).trans (hf.trans hc))
    exact (split_sides (d := price R n) hs hf A B ha hb
      ⟨U,V,b,hu,(Nat.mul_le_mul_right _ hc).trans hv⟩).resolve_left hA
  exact empty_side _ _ _ hb

def bits (R n : ℕ) := height R * (stepBits R n + height R) + 4

omit [Nonempty X] [Nonempty Y] in
theorem Ramsey.small (e : Ramsey f R n) (hn : 0 < n) (k : ℕ)
    (hx : Fintype.card X ≤ 2^R) (hy : Fintype.card Y ≤ 2^R)
    (hf : (bitMatrix f).rank ≤ min R (2^k+1)) :
    Computes f (k * (stepBits R n + height R)+4) := by
  induction k generalizing X Y with
  | zero =>
    apply (computes_rank_succ _).weaken
    simp at hf ⊢
    omega
  | succ k ih =>
    let s := min R (2^(k+1)+1)
    change (bitMatrix f).rank ≤ s at hf
    by_cases hs : 4 ≤ s
    case neg =>
      apply (computes_rank_succ _).weaken
      omega
    have hr : s ≤ R := min_le_left _ _
    have hhalf : (s+1)/2 ≤ min R (2^k+1) := by unfold s; rw [pow_succ]; omega
    have hbig : 2^R < (2:ℕ)^(R+1) := pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _)
    have hc : 2^stepBits R n*(R+1) ≤ 2^(stepBits R n+height R) := by
      rw [pow_add]
      exact Nat.mul_le_mul_left _ (lt_two_height R)
    rw [Nat.succ_mul, Nat.add_comm (k*_), Nat.add_assoc]
    rcases e.direction hn hs hr hf with he|he
    · refine he.compute (Nat.two_pow_pos _) (hx.trans_lt hbig) hc f fun S hS => ?_
      exact ih (e.pull (Subtype.val : ↥S → X) id) (by
        rw [Fintype.card_coe]; exact (card_le_univ _).trans hx) hy (Nat.le_trans hS hhalf)
    apply Computes.swap (f := Function.swap f)
    refine he.compute (Nat.two_pow_pos _) (hy.trans_lt hbig) hc _ fun S hS => ?_
    exact ih (e.swap.pull (Subtype.val : ↥S → Y) id) (by
      rw [Fintype.card_coe]; exact (card_le_univ _).trans hy) hx (Nat.le_trans hS hhalf)

omit [Nonempty X] [Nonempty Y] in
theorem Ramsey.protocol (e : Ramsey f R n) (hn : 0 < n) (hf : (bitMatrix f).rank ≤ R) :
    Computes f (bits R n) := by
  obtain ⟨i,j,hi,hj,l,r,_,_,_,hg,_,comp,_⟩ := finite_reduction f
  have he := Nat.pow_le_pow_right (by decide : 0 < 2) hf
  exact (comp _).mp ((e.pull l r).small hn (height R) (by simpa using hi.trans he)
    (by simpa using hj.trans he) (hg.le.trans (le_min hf
      (hf.trans ((lt_two_height R).le.trans (Nat.le_succ _))))))

end LogRank.Grid
