module

public import LogRank.ReadoutModel

/-! After k answers on actual basis columns, the residual bit rank is at most r minus k plus one. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Readout

open Finset Real
open scoped Classical
open Matrix LogRankConjecture StructureCompetition
variable {X Y I J K : Type} {r k d n m j : ℕ} {f : X → Y → Bool}
variable {a b p q t : ℝ}

variable [Fintype X] [Fintype Y]

theorem residual (f : X → Y → Bool) (hr : (commMatrix f).rank ≤ r) (_hk : k ≤ r) :
    ∃ code : X → Fin k → Bool, ∀ t : Fin k → Bool,
      (commMatrix (fun i : {x // code x = t} => f i.val)).rank ≤ r-k+1 := by
  let M := commMatrix f
  obtain ⟨c,_,hc⟩ := code_columns M
  let code := fun (x : X) (i : Fin k) =>
    if h : i.val < M.rank then f x (c ⟨i,h⟩) else false
  refine ⟨code, fun t => ?_⟩
  let G := {x // code x = t}
  let P := LinearMap.funLeft ℝ ℝ (Subtype.val : G → X)
  let tail := fun i : Fin (M.rank-k) => (⟨k+i.val,by omega⟩ : Fin M.rank)
  let B : Option (Fin (M.rank-k)) → G → ℝ
    | none => 1
    | some i => P (M.col (c (tail i)))
  let W := Submodule.span ℝ (Set.range B)
  have hs (i : Fin M.rank) : P (M.col (c i)) ∈ W := by
    by_cases hi : i.val < k
    · let j : Fin k := ⟨i,hi⟩
      have he : P (M.col (c i)) = (if t j then (1:ℝ) else 0) • B none := by
        funext x
        have hh : f x.val (c i) = t j := by
          have hg := congrFun x.property j
          change (if h : i.val < M.rank then f x.val (c ⟨i,h⟩) else false) = t j at hg
          simpa only [dite_eq_left i.isLt] using hg
        change (if f x.val (c i) then (1:ℝ) else 0) = (if t j then (1:ℝ) else 0) * 1
        rw [hh,mul_one]
      rw [he]
      exact W.smul_mem _ (Submodule.subset_span ⟨none,rfl⟩)
    let j : Fin (M.rank-k) := ⟨i.val-k,by omega⟩
    have he : tail j = i := Fin.ext (Nat.add_sub_of_le (le_of_not_gt hi))
    rw [← he]
    exact Submodule.subset_span ⟨some j,rfl⟩
  have hv : Submodule.span ℝ (Set.range M.col) ≤ W.comap P := by
    rw [← hc]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hs i
  rw [← Matrix.finrank_span_range_col]
  refine le_trans (Submodule.finrank_mono (t := W) ?_) ?_
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hv (Submodule.subset_span (Set.mem_range_self (f := M.col) i))
  apply le_trans (finrank_range_le_card (R := ℝ) B)
  rw [Fintype.card_option,Fintype.card_fin]
  exact Nat.succ_le_succ (Nat.sub_le_sub_right hr _)

end LogRank.Readout
