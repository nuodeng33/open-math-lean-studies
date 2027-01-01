import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Basic

open Finset Polynomial Matrix
namespace Slot

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- All but at most one column have strictly smaller off-diagonal degree
in every row. This also covers a completely diagonal leading matrix. -/
structure Board (M : Matrix I I ℚ[X]) (h : I → ℕ) : Prop where
  cap : ∀ i j, (M i j).natDegree ≤ h i
  tip : ∀ i, (M i i).coeff (h i) ≠ 0
  step : ∀ i j, i ≠ j →
    (M i j).natDegree < h i ∨ ∀ k, k ≠ i → (M k i).natDegree < h k

theorem moved {M : Matrix I I ℚ[X]} {h : I → ℕ} (B : Board M h)
    (σ : Equiv.Perm I) (hs : σ ≠ 1) :
    (∏ i, M (σ i) i).natDegree < ∑ i, h i := by
  have hne : ∃ i, σ i ≠ i := by
    by_contra hn
    exact hs (Equiv.ext (fun i => Classical.byContradiction fun bad => hn ⟨i, bad⟩))
  obtain ⟨j,hj⟩ := hne
  have hh : ∃ i ∈ (univ : Finset I), (M (σ i) i).natDegree < h (σ i) := by
    rcases B.step (σ j) j hj with hl|hr
    · exact ⟨j, mem_univ _, hl⟩
    exact ⟨σ j, mem_univ _, hr _ (fun q => hj (σ.injective q))⟩
  exact lt_of_le_of_lt (natDegree_prod_le univ (fun i => M (σ i) i))
    ((Finset.sum_lt_sum (fun i _ => B.cap (σ i) i) hh).trans_eq (Equiv.sum_comp σ h))

theorem wedge {M : Matrix I I ℚ[X]} {h : I → ℕ} (B : Board M h) :
    M.det ≠ 0 ∧ M.det.natDegree = ∑ i, h i := by
  let top := ∑ i, h i
  have bound : M.det.natDegree ≤ top := by
    rw [Matrix.det_apply]
    apply natDegree_sum_le_of_forall_le
    intro σ _
    refine le_trans (natDegree_smul_le _ _) ?_
    apply le_trans (natDegree_prod_le univ (fun i => M (σ i) i))
    exact (Finset.sum_le_sum (s:=univ) (fun i _ => B.cap (σ i) i)).trans_eq (Equiv.sum_comp σ h)
  have tip : M.det.coeff top ≠ 0 := by
    rw [Matrix.det_apply,finsetSum_coeff,Finset.sum_eq_single_of_mem 1 (mem_univ _)]
    · simp only [map_one,one_smul,Equiv.Perm.one_apply]
      have he : (∏ i, M i i).natDegree = top := by
        rw [natDegree_prod]
        · exact Finset.sum_congr rfl fun i _ =>
            natDegree_eq_of_le_of_coeff_ne_zero (B.cap i i) (B.tip i)
        intro i _ he
        exact B.tip i (by rw [he]; simp)
      rw [←he,coeff_natDegree,leadingCoeff_prod]
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      rw [←coeff_natDegree,natDegree_eq_of_le_of_coeff_ne_zero (B.cap i i) (B.tip i)]
      exact B.tip i
    intro σ _ hs
    exact coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_smul_le _ _) (moved B σ hs))
  exact ⟨fun he => tip (by rw [he];simp),
    natDegree_eq_of_le_of_coeff_ne_zero bound tip⟩

end Slot
