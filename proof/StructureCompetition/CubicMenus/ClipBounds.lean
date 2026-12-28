module

public import StructureCompetition.CubicMenus.Metric

/-!
# Lower bounds for the two clipped tails (CUBIC-MENUS §2)

The input eigenvalues are increasing, the residual eigenvalues below
are decreasing. Reversing the two blocks separately gives a permutation,
so the two Weyl estimates charge disjoint residual coordinates.
-/

@[expose] public section

namespace StructureCompetition.CubicMenus

open MatrixPolynomial
open scoped Matrix.Norms.L2Operator
variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {b t : ℝ}

/-- The prescribed pointwise residual in increasing target order. -/
noncomputable def clipExcess (b : ℝ) (p : Fin (n+1)) (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i.val < n - p.val then max (y i - b) 0 else max (-y i - b) 0

lemma clipExcess_nonneg (b : ℝ) (p : Fin (n+1)) (y : Fin n → ℝ) (i : Fin n) :
    0 ≤ clipExcess b p y i := by
  unfold clipExcess
  split <;> exact le_max_right _ _

/-- The eigenvalue sum for the actual distance between the two points
in the transported Schatten metric. -/
lemma dist_schattenEquiv_rpow_desc (ht : 1 ≤ t) (Y Z : HermitianMat 𝕜 n) :
    dist (schattenEquiv 𝕜 n ht Y) (schattenEquiv 𝕜 n ht Z) ^ t =
      ∑ i, |HermMat.eigDesc (𝕜 := 𝕜) (n := n)
        (⟨Y.val, Y.property⟩ - ⟨Z.val, Z.property⟩) i| ^ t := by
  rw [WithNorm.dist_eq]
  exact schattenNorm_rpow t ht _

private def residualIndex (p : Fin (n+1)) (i : Fin n) : Fin n :=
  ⟨if i.val < n - p.val then n - p.val - 1 - i.val else n - 1 - (i.val - (n - p.val)),
    by split <;> omega⟩

private lemma residualIndex_involutive (p : Fin (n+1)) : Function.Involutive (residualIndex p) := by
  intro i
  apply Fin.ext
  simp only [residualIndex]
  split_ifs <;> omega

private lemma eigDesc_neg_eq_sortedEig (Y : HermitianMat 𝕜 n) (i : Fin n) :
    HermMat.eigDesc (𝕜 := 𝕜) (n := n) (-⟨Y.val, Y.property⟩) i = -Y.sortedEig i := by
  rw [HermMat.eigDesc_neg, eigDesc_eq_sortedEig_rev Y]
  congr 2
  apply Fin.ext
  rw [Fin.val_rev]
  dsimp
  omega

private lemma clipExcess_le_abs_eigDesc (p : Fin (n+1)) (Y Z : HermitianMat 𝕜 n)
    (hZ : Z ∈ cut b p) (i : Fin n) :
    clipExcess b p Y.sortedEig i ≤ |HermMat.eigDesc (𝕜 := 𝕜) (n := n)
      (⟨Y.val, Y.property⟩ - ⟨Z.val, Z.property⟩) (residualIndex p i)| := by
  let X : HermMat 𝕜 n := ⟨Y.val, Y.property⟩
  let W : HermMat 𝕜 n := ⟨Z.val, Z.property⟩
  have hs := (mem_cut_iff p Z).mp hZ
  by_cases h : i.val < n - p.val
  · let j : Fin n := ⟨p.val, by omega⟩
    have hZb := (hs j.rev).1 (by rw [Fin.val_rev]; dsimp [j]; omega)
    have hj : (residualIndex p i).val + j.val < n := by simp only [residualIndex, h, ite_true, j]; omega
    have hw := HermMat.weyl_add_le (X-W) W (i := residualIndex p i) (j := j) hj
    have he : (⟨(residualIndex p i).val + j.val, hj⟩ : Fin n).rev = i := by
      apply Fin.ext
      simp only [Fin.val_rev, residualIndex, h, ite_true, j]
      omega
    rw [sub_add_cancel, eigDesc_eq_sortedEig_rev Y, eigDesc_eq_sortedEig_rev Z, he] at hw
    rw [clipExcess, ite_eq_left h]
    apply max_le _ (abs_nonneg _)
    apply le_trans _ (le_abs_self _)
    exact sub_le_iff_le_add.mpr (hw.trans (add_le_add le_rfl hZb))
  · let j : Fin n := ⟨n - p.val, by omega⟩
    let k : Fin n := ⟨i.val - (n - p.val), by omega⟩
    have hZb := (hs j).2 le_rfl
    have hj : k.val + j.val < n := by dsimp [k, j]; omega
    have he : (⟨k.val+j.val, hj⟩ : Fin n) = i := by apply Fin.ext; dsimp [k, j]; omega
    have hw := HermMat.weyl_add_le (-(X-W)) (-W) (i := k) (j := j) hj
    rw [show -(X-W) + -W = -X from by abel, he, eigDesc_neg_eq_sortedEig Y,
      eigDesc_neg_eq_sortedEig Z, HermMat.eigDesc_neg] at hw
    have hk : (⟨n - 1 - k.val, by omega⟩ : Fin n) = residualIndex p i := by
      apply Fin.ext
      simp only [residualIndex, k, h, ite_false]
    rw [hk] at hw
    rw [clipExcess, ite_eq_right h]
    apply max_le _ (abs_nonneg _)
    apply le_trans _ (neg_le_abs _)
    exact sub_le_iff_le_add.mpr (hw.trans (add_le_add le_rfl (neg_le.mp hZb)))

/-- The lower bound applies even when the approximant does not commute
with the target. -/
theorem clipExcess_sum_le_dist_rpow (ht : 1 ≤ t) (p : Fin (n+1)) (Y Z : HermitianMat 𝕜 n)
    (hZ : Z ∈ cut b p) :
    (∑ i, clipExcess b p Y.sortedEig i ^ t) ≤
      dist (schattenEquiv 𝕜 n ht Y) (schattenEquiv 𝕜 n ht Z) ^ t := by
  let σ := (residualIndex_involutive p).toPerm _
  conv_rhs => rw [dist_schattenEquiv_rpow_desc, ← Equiv.sum_comp σ]
  exact Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (clipExcess_nonneg _ _ _ _)
    (clipExcess_le_abs_eigDesc p Y Z hZ i) (by linarith)

end StructureCompetition.CubicMenus
