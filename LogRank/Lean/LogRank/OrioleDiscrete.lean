module

public import LogRank.OrioleBlocks
public import LogRank.Purl
public import LogRank.RillTransfer

/-! An unconditional bit protocol with growing precision and explicit integer thresholds. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Oriole

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
variable {X Y Z V I : Type} {a b d e j k l m n p q r s t u v z₀ B C G K : ℕ}
    {f : X → Y → Bool} {c : ℝ}
open RillRun (grades slot charge updated grade_scaled grade_shift grade_enough slot_large grades_large)


theorem Plan.protocol [Fintype X] [Fintype Y]
    (h : Plan z₀ n p s B k c) (hr : r+1 ≤ B^(capacity n*p)) (hf : (commMatrix f).rank ≤ r) :
    detCommComplexity f ≤ B^(output n) := by
  have hb := h.toParameters.lo
  have hsmall : r+1 ≤ B^k := hr.trans (Nat.pow_le_pow_right (by omega)
    ((Nat.mul_le_mul_right p (capacity_le n)).trans_eq h.count.symm))
  obtain ⟨P,he,h₁,h₂,hd⟩ := Asym.Blocks.protocol
    (h.blocks (Square.Fast.Brook.Rill.window_inverse h.large) hr) hf
  apply Computes.cost_le
  exact ⟨P,he,hd.trans ((Nat.add_le_add h₁ h₂).trans
    (Precision.protocol_bound (m := energy n+42) (n := energy n+42)
      (Ribbon.high h.toParameters) (h.small_rank hsmall) le_rfl (by omega)
      (by unfold energy output; omega)))⟩

theorem discrete [Fintype X] [Fintype Y]
    (hz : 8 ≤ z₀) (hn : n = z₀^2) (hp : 2^(4096*n) ≤ p) (hs : 2^(2^40*n^2) ≤ s)
    (h : Parameters p s B) (hr : r+1 ≤ B^(capacity n*p)) (hf : (commMatrix f).rank ≤ r) :
    detCommComplexity f ≤ B^(output n) := by
  obtain ⟨_,_,hh⟩ := feasible hz hn hp hs h
  exact hh.protocol hr hf

end LogRank.Oriole
