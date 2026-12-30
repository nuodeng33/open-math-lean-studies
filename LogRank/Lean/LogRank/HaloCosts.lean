module

public import LogRank.HaloWidth
public import LogRank.HaloFusion

/-! Width of the two factors under entrywise multiplication. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Halo

open Finset Real
open scoped Classical
open Matrix LogRankConjecture
variable {X Y I J : Type} {n d r : ℕ} {f : X → Y → Bool}
variable {E O G H : Matrix X X ℝ}
variable {a b s t : ℝ}

variable [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
theorem add_width (A B : Matrix X X ℝ) : (A + B).rank ≤ A.rank + B.rank := by
  rw [← finrank_span_range_col, ← finrank_span_range_col, ← finrank_span_range_col]
  refine le_trans (Submodule.finrank_mono ?_)
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  exact Submodule.mem_sup.mpr ⟨A.col i, Submodule.subset_span ⟨i,rfl⟩,
    B.col i, Submodule.subset_span ⟨i,rfl⟩, by rw [col_add]; rfl⟩

theorem fuse_width (E O G H : Matrix X X ℝ) :
    (both E O G H).rank + (split E O G H).rank ≤ (E.rank + O.rank) * (G.rank + H.rank) := by
  refine (Nat.add_le_add (add_width _ _) (add_width _ _)).trans ?_
  refine (Nat.add_le_add (Nat.add_le_add (width E G) (width O H))
    (Nat.add_le_add (width E H) (width O G))).trans_eq ?_
  ring

theorem capacity (E O : Matrix X X ℝ) (d : ℕ) :
    (shells E O d).1.rank + (shells E O d).2.rank ≤ (E.rank + O.rank)^d := by
  induction d with
  | zero =>
    rw [shells, pow_zero]
    change (full X).rank + (0 : Matrix X X ℝ).rank ≤ 1
    rw [rank_zero, Nat.add_zero]
    exact unit_width
  | succ d ih =>
    rw [shells, pow_succ]
    exact (fuse_width _ _ _ _).trans (Nat.mul_le_mul_right _ ih)

end LogRank.Halo
