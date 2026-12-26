module

public import RA18.SparseIndexSupports
import Mathlib.Tactic.Positivity

/-! At any minimum obstruction of cost below one, every tight
selection has an exterior slack with at least two positive directions.
No assumption on the number of labels above the rank is needed. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {I : Finset ι}

namespace Index

theorem Normal.impossible {Q : Chart ι r} {g : ℝ} {u : Fin r → ℝ}
    {v : Q.J → ℝ} (h : Normal Q g u v) : False := by
  let D : Frame r r := diagonal (fun i => Real.sqrt (Q.d i))
  have hd : IsUnit D := by
    apply mulVec_injective_iff_isUnit.mp
    intro x y he
    funext i
    have hh := congrFun he i
    rw [show D = diagonal _ from rfl,mulVec_diagonal,mulVec_diagonal] at hh
    exact mul_left_cancel₀ (Real.sqrt_pos.mpr (Q.d_pos i)).ne' hh
  have hb : Positive.BasisRows (Q.A*D) Q.lead := by
    intro x i
    rw [← mulVec_mulVec]
    apply mul_left_cancel₀ (Real.sqrt_pos.mpr (Q.d_pos i)).ne'
    exact (Q.scaled (D *ᵥ x) i).trans (mulVec_diagonal _ _ _)
  have hi : Wins (Q.A*D) Q.w Q.I := by
    intro x
    simp only [← mulVec_mulVec]
    exact Q.tight _
  apply Positive.no_spread hb Q.hm.pos Q.budget hi (Q.hm.change hd).lost
  have he (j : Q.J) (i) : cut (Q.A * D) Q.J j i = Q.A j.val i * Real.sqrt (Q.d i) := by
    change (Q.A * D) j.val i = _
    rw [show D = diagonal _ from rfl,Matrix.mul_diagonal]
  have hp {j : Q.J} {i : Fin r} (ht : 0 < Q.T i j) :
      0 < cut (Q.A * D) Q.J j i := by
    rw [he]
    exact mul_pos (pos_of_mul_pos_right ht (Real.sqrt_nonneg _)) (Real.sqrt_pos.mpr (Q.d_pos i))
  refine ⟨fun j i => ?_,fun i => ?_,fun j k => ?_⟩
  · rw [he]
    exact mul_nonneg (nonneg_of_mul_nonneg_right (h.nonneg i j)
      (Real.sqrt_pos.mpr (sub_pos.mpr (Q.e_lt j)))) (Real.sqrt_nonneg _)
  · obtain ⟨j,hj⟩ := h.covers i
    exact ⟨j,hp hj⟩
  obtain ⟨i,hj,hk⟩ := h.overlaps j k
  exact ⟨i,hp hj,hp hk⟩

end Index

/-- On one fixed two-dimensional subspace the unweighted energy
of the complement strictly exceeds the full weighted energy. -/
theorem Minimum.exterior_two (hm : Minimum A w) (ht : ∑ i, w i < 1)
    (hc : I.card = r) (hi : Wins A w I) :
    ∃ x y : Fin r → ℝ, ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 →
      0 < gap A w Iᶜ (a • x + b • y) := by
  by_contra hn
  obtain ⟨_,_,_,_,h⟩ := Index.normal_failure hm ht hc hi hn
  exact h.impossible

end RA18.Weight
