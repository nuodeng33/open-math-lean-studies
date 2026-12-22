module

public import StructureCompetition.CubicMenus.Cover
public import StructureCompetition.Symmetric.RawThinNative
public import StructureCompetition.MatrixPolynomial.Main

@[expose] public section

namespace StructureCompetition.CubicMenus

open StructureCompetition.MatrixPolynomial OddPosLeadPoly
open scoped Matrix.Norms.L2Operator
variable {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} {a b t : ℝ}

/-- The change of target metric is made before forming any components. -/
abbrev Schatten (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) {t : ℝ} (ht : 1 ≤ t) :=
  WithNorm (StructureCompetition.schattenNorm 𝕜 n t ht)

noncomputable def schattenEquiv (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    HermitianMat 𝕜 n ≃ₜ Schatten 𝕜 n ht :=
  toHermitianSubmodule.toHomeomorph.trans
    (RankOneAtom.normHomeomorph (X := hermitianSubmodule 𝕜 n)
      (StructureCompetition.schattenNorm 𝕜 n t ht))

noncomputable def normCut (ht : 1 ≤ t) (b : ℝ) (p : Fin (n+1)) : Set (Schatten 𝕜 n ht) :=
  schattenEquiv 𝕜 n ht '' cut b p

theorem schattenEquiv_apply (ht : 1 ≤ t) (Y : HermitianMat 𝕜 n) :
    schattenEquiv 𝕜 n ht Y =
      WithNorm.ofX (StructureCompetition.schattenNorm 𝕜 n t ht) ⟨Y.val,Y.property⟩ := rfl

/-- The two constructions order the same spectrum in opposite directions. -/
lemma eigDesc_eq_sortedEig_rev (Y : HermitianMat 𝕜 n) (i : Fin n) :
    HermMat.eigDesc (𝕜 := 𝕜) (n := n) ⟨Y.val,Y.property⟩ i = Y.sortedEig i.rev := by
  rw [HermMat.eigDesc_eq_eigenvalues₀]
  simp [HermitianMat.sortedEig,HermitianMat.sortedEquiv]

theorem norm_schattenEquiv (ht : 1 ≤ t) (Y : HermitianMat 𝕜 n) :
    ‖schattenEquiv 𝕜 n ht Y‖ = MatrixPolynomial.schattenNorm t Y := by
  change (∑ i, |HermMat.eigDesc (𝕜 := 𝕜) (n := n) ⟨Y.val,Y.property⟩ i|^t)^(1/t) = _
  simp_rw [eigDesc_eq_sortedEig_rev]
  unfold MatrixPolynomial.schattenNorm
  congr 1
  exact Equiv.sum_comp Fin.revPerm (fun i => |Y.sortedEig i|^t)

theorem normCut_closed (ht : 1 ≤ t) (ha : 0 < a) (p : Fin (n+1)) :
    IsClosed (normCut (𝕜 := 𝕜) ht (2*a^3) p) :=
  (schattenEquiv 𝕜 n ht).isClosedMap _ (cut_closed ha p)

theorem normCut_nonempty (ht : 1 ≤ t) (ha : 0 < a) (p : Fin (n+1)) :
    (normCut (𝕜 := 𝕜) ht (2*a^3) p).Nonempty :=
  (cut_nonempty ha p).image (schattenEquiv 𝕜 n ht)

@[simp] lemma mem_normCut (ht : 1 ≤ t) (b : ℝ) (p : Fin (n+1)) (Y : HermitianMat 𝕜 n) :
    schattenEquiv 𝕜 n ht Y ∈ normCut ht b p ↔ Y ∈ cut b p :=
  (schattenEquiv 𝕜 n ht).injective.mem_set_image

end StructureCompetition.CubicMenus
