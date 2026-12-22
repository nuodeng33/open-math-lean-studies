module

public import StructureCompetition.MatrixPolynomial.LeadingSignRanges
public import StructureCompetition.MatrixPolynomial.MaximalWords

/-!
# Sorting outputs after a change of leading sign

Negation reverses spectral order with multiplicities. Scalar branch
indices stay in input order. Only the positions in the word reverse.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace StructureCompetition.MatrixPolynomial.OddRealPoly

open Set

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (P : OddRealPoly)

noncomputable def position : Equiv.Perm (Fin n) :=
  if 0 < P.p.leadingCoeff then Equiv.refl _ else Fin.revPerm

theorem position_twice (i : Fin n) : P.position (P.position i) = i := by
  unfold position
  split
  · rfl
  exact Fin.rev_rev _

theorem scalarSign_twice (x : ℝ) : P.scalarSign (P.scalarSign x) = x := by
  rw [scalarSign_apply, scalarSign_apply]
  split
  · rfl
  exact neg_neg _

/-- The characteristic polynomial of a real diagonal is unchanged
by reversing its entries, even at repeated eigenvalues. -/
private lemma diag_rev (d : Fin n → ℝ) :
    (HermitianMat.diag (𝕜 := 𝕜) d).sortedEig = (HermitianMat.diag (𝕜 := 𝕜) (d ∘ Fin.rev)).sortedEig := by
  let A := HermitianMat.diag (𝕜 := 𝕜) d
  let B := HermitianMat.diag (𝕜 := 𝕜) (d ∘ Fin.rev)
  have hpoly : A.val.charpoly = B.val.charpoly := by
    simp only [A,B,HermitianMat.diag,Matrix.charpoly_diagonal,Function.comp_apply]
    exact (Equiv.prod_comp Fin.revPerm (fun i => Polynomial.X - Polynomial.C (d i : 𝕜))).symm
  have he : A.property.eigenvalues₀ = B.property.eigenvalues₀ := by
    rw [← List.ofFn_inj,← A.property.sort_roots_charpoly_eq_eigenvalues₀,
      ← B.property.sort_roots_charpoly_eq_eigenvalues₀,hpoly]
  exact funext fun _ => congrFun he _

theorem reflect_sorted (Y : HermitianMat 𝕜 n) (i : Fin n) :
    (reflect Y).sortedEig i = -Y.sortedEig i.rev := by
  let d : Fin n → ℝ := fun i => -Y.sortedEig i
  have he : reflect Y = HermitianMat.conj Y.sortedUnitary (HermitianMat.diag d) := by
    apply Subtype.ext
    have hdiag : (HermitianMat.diag (𝕜 := 𝕜) d).val =
        -(HermitianMat.diag (𝕜 := 𝕜) Y.sortedEig).val := by
      simp [HermitianMat.diag,d,Matrix.diagonal_neg]
    change -Y.val = Y.sortedUnitary.val * (HermitianMat.diag d).val * Y.sortedUnitary.valᴴ
    rw [hdiag,mul_neg,neg_mul]
    exact congrArg (fun A : HermitianMat 𝕜 n => -A.val) Y.spectral_eq_conj_sortedDiag
  have hm : Monotone (d ∘ Fin.rev) := by
    intro a b hab
    exact neg_le_neg (Y.sortedEig_monotone (Fin.rev_le_rev.mpr hab))
  rw [he,sortedEig_conj,diag_rev,HermitianMat.sortedEig_diag hm]
  rfl

theorem matrixSign_sorted (Y : HermitianMat 𝕜 n) (i : Fin n) :
    (P.matrixSign Y).sortedEig i = P.scalarSign (Y.sortedEig (P.position i)) := by
  rw [scalarSign_apply]
  unfold position matrixSign
  split
  · rfl
  exact reflect_sorted Y i

lemma sorted_values {y : Fin n → ℝ} (hy : StrictMono y) :
    StrictMono (fun i => P.scalarSign (y (P.position i))) := by
  intro i j hij
  simp only [scalarSign_apply,position]
  split
  · exact hy hij
  exact neg_lt_neg (hy (Fin.rev_lt_rev.mpr hij))

/-- The strict test uses the open images under P itself. -/
def feasible (w : Fin n → P.Letter) : Prop :=
  ∃ y : Fin n → ℝ, StrictMono y ∧ ∀ i, y i ∈ P.branchImage (w i)

theorem feasible_iff (w : Fin n → P.Letter) :
    P.feasible (w ∘ P.position) ↔ IsFeasibleWord P.positive w := by
  rw [isFeasibleWord_iff_exists_strictMono]
  constructor
  · rintro ⟨y,hy,hm⟩
    refine ⟨_,P.sorted_values hy,fun i => ?_⟩
    have h := hm (P.position i)
    rw [Function.comp_apply,P.position_twice,P.branchImage_eq] at h
    obtain ⟨a,ha,hea⟩ := h
    rw [← hea,P.scalarSign_twice]
    exact ha
  · rintro ⟨y,hy,hm⟩
    refine ⟨_,P.sorted_values hy,fun i => ?_⟩
    rw [P.branchImage_eq]
    exact mem_image_of_mem _ (hm _)

end StructureCompetition.MatrixPolynomial.OddRealPoly
