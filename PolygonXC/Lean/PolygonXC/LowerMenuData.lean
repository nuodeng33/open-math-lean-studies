module

public import PolygonXC.LowerGeneric
public import PolygonXC.Rank
public import Mathlib.Logic.Equiv.Fin.Basic
import PolygonXC.Axis
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# A bounded rank-three matrix with two supports per column

Choose a planar chain with all coordinates algebraically independent. A strict supporting
slope at a sample belongs to an open interval of valid slopes, so each point admits two
distinct such lines. Rows are the slacks of these lines, divided by a common positive
number. The matrix depends only on the point configuration and the supporting lines.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped EuclideanGeometry

namespace PolygonXC.Dictionary

structure PairedSupports (m : ℕ) where
  p : Fin m → ℝ²
  independent : AlgebraicIndependent ℚ (fun a : Fin m × Fin 2 ↦ p a.1 a.2)
  s : Fin 2 → Fin m → ℝ
  distinct : ∀ i, s 0 i ≠ s 1 i
  valid : ∀ l i j, 0 ≤ p j 1 - p i 1 - s l i * (p j 0 - p i 0)

namespace PairedSupports

variable {m : ℕ}

lemma exists_of_size (m : ℕ) : Nonempty (PairedSupports m) := by
  obtain ⟨p, hc, hi, _⟩ := generic_chain_exists m
  obtain ⟨s, _, hs⟩ := hc.supports
  let valid := fun i : Fin m ↦ {a : ℝ | ∀ j, j ≠ i →
    0 < p j 1 - p i 1 - a * (p j 0 - p i 0)}
  have hopen (i : Fin m) : IsOpen (valid i) := by
    simp only [valid, Set.ofPred_forall]
    refine isOpen_iInter_of_finite (fun _ ↦ isOpen_iInter_of_finite (fun _ ↦ ?_))
    exact isOpen_lt continuous_const (by fun_prop)
  have hnext (i : Fin m) : ∃ b ∈ valid i, s i < b := by
    have hsi : s i ∈ valid i := fun j ↦ hs j i
    obtain ⟨a, b, ⟨ha, hb⟩, hsub⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp ((hopen i).mem_nhds hsi)
    obtain ⟨u, hu, hu'⟩ := exists_between hb
    exact ⟨u, hsub ⟨ha.trans hu, hu'⟩, hu⟩
  choose t ht hlt using hnext
  refine ⟨⟨p, hi, ![s, t], fun i ↦ (hlt i).ne, fun l i j ↦ ?_⟩⟩
  by_cases h : j = i
  · simp [h]
  fin_cases l
  · exact (hs j i h).le
  · exact (ht i j h).le

variable (q : PairedSupports m)

def slack (u : Fin 2 × Fin m) (j : Fin m) : ℝ :=
  q.p j 1 - q.p u.2 1 - q.s u.1 u.2 * (q.p j 0 - q.p u.2 0)

lemma slack_nn (u : Fin 2 × Fin m) (j : Fin m) : 0 ≤ q.slack u j :=
  q.valid u.1 u.2 j

@[simp] lemma slack_self (l : Fin 2) (i : Fin m) : q.slack (l, i) i = 0 := by
  simp [slack]

def scale : ℝ := (∑ a : (Fin 2 × Fin m) × Fin m, q.slack a.1 a.2) + 1

lemma scale_pos : 0 < q.scale :=
  add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun _ _ ↦ q.slack_nn _ _)) zero_lt_one

def matrix : Matrix (Fin (2 * m)) (Fin m) ℝ :=
  Matrix.of (fun i j ↦ q.slack (finProdFinEquiv.symm i) j / q.scale)

lemma matrix_at (u : Fin 2 × Fin m) (j : Fin m) :
    q.matrix (finProdFinEquiv u) j = q.slack u j / q.scale := by
  simp only [matrix, Matrix.of_apply, Equiv.symm_apply_apply]

lemma bounds (i : Fin (2 * m)) (j : Fin m) : 0 ≤ q.matrix i j ∧ q.matrix i j ≤ 1 := by
  change 0 ≤ q.slack _ j / q.scale ∧ q.slack (finProdFinEquiv.symm i) j / q.scale ≤ 1
  refine ⟨div_nonneg (q.slack_nn _ _) q.scale_pos.le, (div_le_one q.scale_pos).mpr ?_⟩
  exact (Finset.single_le_sum
    (f := fun a : (Fin 2 × Fin m) × Fin m ↦ q.slack a.1 a.2)
    (fun _ _ ↦ q.slack_nn _ _) (Finset.mem_univ (finProdFinEquiv.symm i, j))).trans
      (le_add_of_nonneg_right zero_le_one)

/-- All rows are affine forms on the same two coordinates. -/
lemma rank_le : q.matrix.rank ≤ 3 := by
  let X : Matrix (Fin (2 * m)) (Fin 3) ℝ := Matrix.of fun i k ↦
    let u : Fin 2 × Fin m := finProdFinEquiv.symm i
    ![q.s u.1 u.2 * q.p u.2 0 - q.p u.2 1, -q.s u.1 u.2, 1] k / q.scale
  let Y : Matrix (Fin 3) (Fin m) ℝ :=
    Matrix.of fun k j ↦ ![1, q.p j 0, q.p j 1] k
  have he : q.matrix = X * Y := by
    ext i j
    simp [matrix, slack, X, Y, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  rw [he]
  exact (Matrix.rank_mul_le_left X Y).trans (by simpa using X.rank_le_card_width)

end PairedSupports
end PolygonXC.Dictionary
