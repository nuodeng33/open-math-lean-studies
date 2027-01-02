import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Basic.Real.Basic

namespace PoleRank
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def picked (S : Set (ι → ℤ)) (I : Finset ι) (M : Matrix ι ι ℤ) : Prop :=
  M.det ≠ 0 ∧ (∀ i ∈ I, M i ∈ S) ∧ ∀ i ∉ I, M i = (1 : Matrix ι ι ℤ) i

theorem select (S : Set (ι → ℤ)) :
    ∃ (I : Finset ι) (M : Matrix ι ι ℤ),
      picked S I M ∧ ∀ z ∈ S, ∀ i ∉ I, (M.updateRow i z).det = 0 := by
  classical
  let F := univ.filter fun I : Finset ι => ∃ M, picked S I M
  have n : F.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_univ _, 1, ?_⟩⟩
    simp [picked]
  obtain ⟨I, hI, hmax⟩ := F.exists_max_image Finset.card n
  obtain ⟨M, hM⟩ := (mem_filter.mp hI).2
  refine ⟨I, M, hM, ?_⟩
  intro z hz i hi
  by_contra hn
  have aux : picked S (insert i I) (M.updateRow i z) := by
    refine ⟨hn, ?_, ?_⟩
    · intro j hj
      by_cases e : j = i
      · subst j
        simpa using hz
      · rw [Matrix.updateRow_ne e]
        exact hM.2.1 j ((mem_insert.mp hj).resolve_left e)
    · intro j hj
      simp only [mem_insert, not_or] at hj
      rw [Matrix.updateRow_ne hj.1, hM.2.2 j hj.2]
  have hm := hmax (insert i I) (mem_filter.mpr ⟨mem_univ _, _, aux⟩)
  rw [card_insert_of_notMem hi] at hm
  exact Nat.not_succ_le_self _ hm

def row (z : ι → ℤ) : ι → ℝ := fun i => z i
def realM (M : Matrix ι ι ℤ) : Matrix ι ι ℝ := M.map (fun z => (z : ℝ))

theorem gap {M : Matrix ι ι ℤ} (h : M.det ≠ 0) :
    1 ≤ |(realM M).det| := by
  unfold realM
  rw [← Int.cast_det, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs h

theorem swap (M : Matrix ι ι ℤ) (z : ι → ℤ) (i : ι)
    (h : (M.updateRow i z).det = 0) :
    (realM M)ᵀ.cramer (row z) i = 0 := by
  rw [cramer_transpose_apply]
  have e := congrArg (fun t : ℤ => (t : ℝ)) h
  rw [Int.cast_det, map_updateRow, Int.cast_zero] at e
  exact e

end PoleRank
