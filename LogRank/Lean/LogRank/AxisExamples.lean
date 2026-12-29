module

public import LogRank.AxisSizes

/-! One table for all nonuniform common laws and all extensions with a fixed positive power of rank as additive slack. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Axis

open Finset Matrix Module Switchboard LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q a b c d h k m n r p : ℕ}


open BlockLift

theorem examples (hk : 128 ≤ k) :
    ∃ F : Input (width k) (arity k) (Base k) → Query (width k) (arity k) (Base k) → Bool,
      2^(scale k - 1) ≤ (commMatrix F).rank ∧
      (commMatrix F).rank ≤ ((2:ℕ)^k)^2203385331712 ∧
      scale k * scale k / 2 ≤ detCommComplexity F ∧
      detCommComplexity F ≤ 8192*scale k*scale k+scale k+3*k+17 ∧
      Rigid (scale k) (5*k) (2^k) (2^k) F := by
  obtain ⟨f,hf⟩ := stable_family (by omega : 0 < 5*k) (Switchboard.cost hk).1
  have hs : 0 < width k := Nat.two_pow_pos _
  have hq : 0 < arity k := Nat.two_pow_pos _
  have hx : Nonempty (Base k) := Fintype.card_pos_iff.mp (by rw [assigned]; positivity)
  refine ⟨bundle (width k) (arity k) f,hf.raw.rank.1.trans (rank_floor hs hq f),
    ?_,hf.raw.depth.1.trans (depth_floor f hs hq),?_,resistant hf (Classical.choice hx)
      (plenty k).1 (charge hk) (fraction hk)⟩
  · exact (rank_bundle _ _ f).trans ((Nat.mul_le_mul_left _ hf.raw.rank.2).trans
      ((rank_bill hk).trans_eq (size_relation _)))
  apply (depth_upper (f := f) (width k) (arity k) hq).trans
  simp only [height,width,arity,Nat.log_pow (by decide : 1 < 2)]
  have := hf.raw.depth.2
  omega

end LogRank.Axis
