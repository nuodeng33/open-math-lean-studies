module

public import LogRank.AllPriorsStep

/-! A worst-case deterministic protocol on the very same table.
Neither the hypothesis nor the recursion asks for approximations on
unrelated tables that happen to have the same real rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Nonempty X] [Nonempty Y] [Nonempty I] [Nonempty J]
    {p u : X → ℝ} {q v : Y → ℝ} {a : I → ℝ} {c : J → ℝ}
    {l : I → X} {r : J → Y} {f : X → Y → Bool} {b : Bool} {H L R : ℕ}

def totalBits (R L : ℕ) := height R*(blockBits R L + height R)+4

omit [Nonempty X] [Nonempty Y] in
theorem UniformTest.levels (e : UniformTest f L) (k : ℕ)
    (hf : (bitMatrix f).rank ≤ min R (2^k+1)) :
    Computes f (k * (blockBits R L + height R)+4) := by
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
    have hbig : 2^s < (2:ℕ)^(s+1) := pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _)
    have hc : 2^blockBits R L*(s+1) ≤ 2^(blockBits R L+height R) := by
      rw [pow_add]
      exact Nat.mul_le_mul_left _ ((Nat.succ_le_succ hr).trans (lt_two_height R))
    obtain ⟨n,m,hn,hm,l,r,_,_,_,hg,_,comp,_⟩ := finite_reduction f
    let g := fun i j => f (l i) (r j)
    have hx : Fintype.card (Fin n) < 2^(s+1) := by
      rw [Fintype.card_fin]
      exact (hn.trans (Nat.pow_le_pow_right (by decide) hf)).trans_lt hbig
    have hy : Fintype.card (Fin m) < 2^(s+1) := by
      rw [Fintype.card_fin]
      exact (hm.trans (Nat.pow_le_pow_right (by decide) hf)).trans_lt hbig
    have eg : UniformTest g L := e.pull l r
    rw [Nat.succ_mul, Nat.add_comm (k*_), Nat.add_assoc]
    apply (comp _).mp
    rcases eg.direction hs hr (hg.le.trans hf) with he|he
    · exact he.compute (Nat.two_pow_pos _) hx hc g fun S hS =>
        ih (eg.pull (Subtype.val : ↥S → Fin n) id) (Nat.le_trans hS hhalf)
    exact (he.compute (Nat.two_pow_pos _) hy hc (Function.swap g) fun S hS =>
      ih (eg.swap.pull (Subtype.val : ↥S → Fin m) id) (Nat.le_trans hS hhalf)).swap

omit [Nonempty X] [Nonempty Y] in
theorem Fits.protocol (e : Fits f L) :
    Computes f (totalBits (bitMatrix f).rank L) :=
  e.test.levels (height (bitMatrix f).rank)
    (le_min le_rfl ((lt_two_height _).le.trans (Nat.le_succ _)))

end LogRank.Signal
