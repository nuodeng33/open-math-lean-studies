module

public import LogRank.BoardParameters

/-! Exact examples where almost every public difference is quadratically costly even after enlarging the table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Switchboard

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s a b c d h k n r : ℕ}


open BlockLift

theorem board_cost [Fintype X] [Fintype Y] (f : X → Y → Bool) (hs : 0 < s) :
    detCommComplexity f ≤ detCommComplexity (board s f) :=
  ((computes_min (board s f)).pullInputs (fun x => (⟨0,hs⟩,fun _ => x))
    (fun y => (fun _ => 0,y))).cost_le

theorem examples (hk : 128 ≤ k) :
    ∃ F : Row (width k) (Base k) → Col (width k) (Base k) → Bool,
      2^(scale k - 1) ≤ (commMatrix F).rank ∧ (commMatrix F).rank ≤ 2^(131332*scale k) ∧
      scale k * scale k / 2 ≤ detCommComplexity F ∧
      detCommComplexity F ≤ 8192*scale k*scale k+scale k+k+5 ∧
      Rigid (scale k) (5*k) k (2^k) F := by
  obtain ⟨hm,hc⟩ := cost hk
  obtain ⟨f,hf⟩ := stable_family (by omega : 0 < 5*k) hm
  have hs : 0 < width k := Nat.two_pow_pos _
  have hx : Nonempty (Base k) := Fintype.card_pos_iff.mp (by rw [assigned]; positivity)
  refine ⟨board (width k) f,hf.raw.rank.1.trans (sub_board hs f),?_,
    hf.raw.depth.1.trans (board_cost f hs),?_,rigid hf (Classical.choice hx) (slack hk)
      (fraction hk)⟩
  · exact (rank_board _ f).trans ((Nat.mul_le_mul_left _ hf.raw.rank.2).trans hc)
  apply (depth_upper (f := f) (width k)).trans
  rw [height,width,Nat.log_pow (by decide)]
  have := hf.raw.depth.2
  omega

end LogRank.Switchboard
