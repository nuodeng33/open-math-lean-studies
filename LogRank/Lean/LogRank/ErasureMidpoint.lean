module

public import LogRank.ErasureDirect

/-! A line containing the constant midpoint is available at every positive dimension. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Erasure

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Greedy
variable {z a s j : ℕ} {f : X → Y → Bool}

open RealMenu StructureCompetition Module

variable [Fintype X] [Fintype Y]

theorem midpoint (f : X → Y → Bool) (hd : 0 < d) (hj : 0 < j) :
    freeMenuError f d j ≤ 1/2 := by
  let u : Y → ℝ := fun _ => 1/2
  let A := Submodule.span ℝ ({u} : Set (Y → ℝ))
  have ha : finrank ℝ A ≤ d :=
    (finrank_span_le_card (R := ℝ) ({u} : Set (Y → ℝ))).trans (by simp; omega)
  let i : FreeIndex Y d := ⟨A,ha⟩
  have hi : u ∈ freeStrategy Y d i := Submodule.subset_span (Set.mem_singleton _)
  have he : ({i} : Finset (FreeIndex Y d)).card ≤ j := by simp; omega
  have hn := singleton_nonempty i
  refine (W_le_menuErr _ (targets_compact f) (targets_nonempty f) {i} hn he).trans ?_
  rw [menuErr_le_iff _ (targets_nonempty f) _ hn _ (targets_compact f)]
  intro x hx
  apply (inf'_le (f := fun i => strategyErr (freeStrategy Y d) i x) (mem_singleton_self i)).trans
  rw [strategyErr_eq_infDist_S]
  apply (Metric.infDist_le_dist_of_mem hi).trans
  rw [dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 1/2)]
  intro y
  rcases targets_cases hx with rfl | ⟨a,rfl⟩
  · norm_num [u,Real.dist_eq]
  change dist (bitMatrix f a y) (u y) ≤ _
  rw [bitMatrix_apply]
  cases h : f a y <;> norm_num [u,Real.dist_eq]

end LogRank.Erasure
