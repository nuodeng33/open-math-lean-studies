module

public import ShiftProfiles.Response

@[expose] public section
namespace MultiplicationBudget.ShiftProfiles
open Polynomial CutRanks Variations
noncomputable section

open Module Submodule ReverseBounds
open Variations.Route

variable {K : Type} [Field K] [CharZero K] {P : Route K} {b r n t i h : ℕ}
  {A J : Finset ℕ} {W U V : Space K} {x : ℕ → K[X]} {Γ : ℕ → Finset K}

def deficit (i : ℕ) (V : Space K) := i+2 - finrank K V

/-- Intersecting the first response with W loses only the preceding
nonpivot positions. Restricting the current row costs the same number. -/
structure Split (P : Route K) (W : Space K) (i r h k e : ℕ) (U V : Space K) : Prop where
  left : U ≤ P.V i
  right : V ≤ P.V i
  one : deficit i U ≤ k + e
  two : deficit i V ≤ k + e
  total : deficit i U + deficit i V ≤ 2*k + e
  score_le : score U r + (1-(h:ℝ)/(r+1)) * score V r - h ≤ score W r

lemma split_at (valid : P.Valid b n) (ht : t ≤ n) (hw : W ≤ P.V t)
    (ord : ordered P W t J)
    (rows : Rows P W t J x Γ) (sel : Anchors h h x (pool J t) A)
    {S : Directions K} (fs : Route.finite S)
    (fix : ∀ d ∈ S, ∀ j ∈ A, ∀ a ∈ Γ j, d a = 0)
    (mem : i ∈ pool J t) (out : i ∉ A) (le : h ≤ r) :
    ∃ U V, Split P W i r h (prior J (i+2)).card (P.loss S i) U V := by
  have lt := (pool_mem.mp mem).1
  have hi := lt.trans_le ht
  let T := Route.restrict S (Γ i)
  let U := W ⊓ P.first S i
  let V := P.second T i
  have wf := (history_bound (valid.history ht)).mono hw
  have ff := valid.bound_first hi S
  have vf := valid.bound_second hi T
  have fsub := valid.first_le hi S
  have usub : U ≤ P.V i := inf_le_right.trans fsub
  have record := collect_bound (register P) (prior J (i+2))
  have rank : finrank K (P.first S i) ≤ finrank K U + (prior J (i+2)).card :=
    (subrank wf record (fsub.trans (ord.subspace valid ht lt.le)) ff).trans
      (Nat.add_le_add_left record.le _)
  have cost : P.loss T i ≤ P.loss S i + (prior J (i+2)).card :=
    (valid.restrict_single fs _ hi).trans (Nat.add_le_add_left (rows.cost _ mem) _)
  have total := valid.loss_eq hi T
  have fee := valid.loss_eq hi S
  have second := (valid.bound_second hi S).le
  have first : finrank K (P.first T i) ≤ finrank K (P.first S i) := by
    have := ff.finite
    exact Submodule.finrank_mono (Submodule.map_mono (P.freeze_mono
      (show T ≤ S from inf_le_left) _))
  have left := ff.le
  have right : finrank K V ≤ i+2 := vf.le
  change P.loss T i + (finrank K (P.first T i) + finrank K V) = _ at total
  refine ⟨U,V,usub,valid.second_le hi T,?_,?_,?_,?_⟩
  · unfold deficit;omega
  · unfold deficit;omega
  · unfold deficit;omega
  obtain ⟨q,nq,hq,eq⟩ := sel.rejection _ mem out
  have fn := nonvanishing valid hi
  refine transfer wf.finite vf.finite inf_le_left (inf_le_right.trans (first_low P i S))
    (mul_ne_zero nq fn) ?_ le (fun p hp => response rows sel fix mem hq eq hp)
  rw [natDegree_mul nq fn,a]
  omega

end
end MultiplicationBudget.ShiftProfiles
