module

public import StructureCompetition.CubicMenus.ClipBounds

/-!
# A minimizing matrix in the target eigenbasis (CUBIC-MENUS §2)

The clipped vector stays increasing. The residual diagonal need not be
increasing, so we compare characteristic polynomials before summing its
absolute eigenvalue powers with multiplicities.
-/

@[expose] public section

namespace StructureCompetition.CubicMenus

open MatrixPolynomial
open scoped Matrix.Norms.L2Operator
variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {b t : ℝ}

/-- Cap the first block at b and floor the second at -b. -/
noncomputable def clipValues (b : ℝ) (p : Fin (n+1)) (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i.val < n - p.val then min (y i) b else max (y i) (-b)

lemma clipValues_mono (b : ℝ) (p : Fin (n+1)) {y : Fin n → ℝ} (hy : Monotone y) :
    Monotone (clipValues b p y) := by
  intro i j hij
  unfold clipValues
  split_ifs with hi hj
  · exact min_le_min (hy hij) le_rfl
  · exact (min_le_left _ _).trans ((hy hij).trans (le_max_left _ _))
  · omega
  · exact max_le_max (hy hij) le_rfl

lemma abs_sub_clipValues (b : ℝ) (p : Fin (n+1)) (y : Fin n → ℝ) (i : Fin n) :
    |y i - clipValues b p y i| = clipExcess b p y i := by
  unfold clipValues clipExcess
  split
  · rcases le_total (y i) b with h|h
    · rw [min_eq_left h, sub_self, abs_zero, max_eq_right (sub_nonpos.mpr h)]
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr h)]
  · rcases le_total (y i) (-b) with h|h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h), max_eq_left (by linarith)]
      ring
    · rw [max_eq_left h, sub_self, abs_zero, max_eq_right (by linarith)]

/-- A concrete matrix diagonal in the same orthonormal basis as the target. -/
noncomputable def clipMatrix (b : ℝ) (p : Fin (n+1)) (Y : HermitianMat 𝕜 n) :
    HermitianMat 𝕜 n :=
  HermitianMat.conj Y.sortedUnitary (HermitianMat.diag (clipValues b p Y.sortedEig))

theorem sortedEig_clipMatrix (b : ℝ) (p : Fin (n+1)) (Y : HermitianMat 𝕜 n) :
    (clipMatrix b p Y).sortedEig = clipValues b p Y.sortedEig := by
  rw [clipMatrix, sortedEig_conj, HermitianMat.sortedEig_diag (clipValues_mono _ _ Y.sortedEig_monotone)]

theorem clipMatrix_mem_cut (b : ℝ) (p : Fin (n+1)) (Y : HermitianMat 𝕜 n) :
    clipMatrix b p Y ∈ cut b p := by
  rw [mem_cut_iff, sortedEig_clipMatrix]
  intro i
  constructor
  · intro hi
    rw [clipValues, ite_eq_left hi]
    exact min_le_right _ _
  · intro hi
    rw [clipValues, ite_eq_right hi.not_gt]
    exact le_max_right _ _

/-- Sorting any real diagonal, with full multiplicity, recovers its spectrum. -/
theorem sortedEig_diag_sort (𝕜 : Type*) [RCLike 𝕜] (d : Fin n → ℝ) :
    (HermitianMat.diag (𝕜 := 𝕜) d).sortedEig = d ∘ Tuple.sort d := by
  let A : HermitianMat 𝕜 n := HermitianMat.diag d
  let B : HermitianMat 𝕜 n := HermitianMat.diag (d ∘ Tuple.sort d)
  have hpoly : A.val.charpoly = B.val.charpoly := by
    simp only [A, B, HermitianMat.diag, Matrix.charpoly_diagonal, Function.comp_apply]
    exact (Equiv.prod_comp (Tuple.sort d) (fun i => Polynomial.X - Polynomial.C (d i : 𝕜))).symm
  have he : A.property.eigenvalues₀ = B.property.eigenvalues₀ := by
    rw [← List.ofFn_inj, ← A.property.sort_roots_charpoly_eq_eigenvalues₀,
      ← B.property.sort_roots_charpoly_eq_eigenvalues₀, hpoly]
  calc
    A.sortedEig = B.sortedEig := by
      funext i
      exact congrFun he _
    _ = _ := HermitianMat.sortedEig_diag (Tuple.monotone_sort d)

private lemma schatten_dist_sub_rpow (ht : 1 ≤ t) (Y Z R : HermitianMat 𝕜 n)
    (hR : Y.val - Z.val = R.val) :
    dist (schattenEquiv 𝕜 n ht Y) (schattenEquiv 𝕜 n ht Z) ^ t =
      ∑ i, |R.sortedEig i| ^ t := by
  have he : (⟨Y.val, Y.property⟩ - ⟨Z.val, Z.property⟩ : HermMat 𝕜 n) =
      ⟨R.val, R.property⟩ := Subtype.ext hR
  rw [dist_schattenEquiv_rpow_desc, he]
  simp_rw [eigDesc_eq_sortedEig_rev R]
  exact Equiv.sum_comp Fin.revPerm (fun i => |R.sortedEig i| ^ t)

private lemma sub_clipMatrix (b : ℝ) (p : Fin (n+1)) (Y : HermitianMat 𝕜 n) :
    Y.val - (clipMatrix b p Y).val = (HermitianMat.conj Y.sortedUnitary
      (HermitianMat.diag (fun i => Y.sortedEig i - clipValues b p Y.sortedEig i))).val := by
  conv_lhs => lhs; rw [HermitianMat.spectral_eq_conj_sortedDiag Y]
  simp only [clipMatrix, HermitianMat.conj, HermitianMat.diag]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2
  ext i j
  by_cases h : i = j <;> simp [h]

/-- The concrete clipped matrix has exactly the claimed residual mass. -/
theorem dist_clipMatrix_rpow (ht : 1 ≤ t) (b : ℝ) (p : Fin (n+1)) (Y : HermitianMat 𝕜 n) :
    dist (schattenEquiv 𝕜 n ht Y) (schattenEquiv 𝕜 n ht (clipMatrix b p Y)) ^ t =
      ∑ i, clipExcess b p Y.sortedEig i ^ t := by
  rw [schatten_dist_sub_rpow ht _ _ _ (sub_clipMatrix b p Y), sortedEig_conj, sortedEig_diag_sort]
  simp only [Function.comp_apply, abs_sub_clipValues]
  exact Equiv.sum_comp _ (fun i => clipExcess b p Y.sortedEig i ^ t)

end StructureCompetition.CubicMenus
