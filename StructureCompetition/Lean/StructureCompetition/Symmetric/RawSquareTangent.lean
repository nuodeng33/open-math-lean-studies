module

public import StructureCompetition.Symmetric.RawSquareDerivative

@[expose] public section
open scoped Matrix Matrix.Norms.Elementwise Topology
open Filter Matrix
namespace StructureCompetition.RankOneAtom
open HermMat
variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}

/-! The attainable derivative block of a signed frame.

The condition on two test vectors is intrinsic. Orthogonal coordinates
with the column space first turn it into a zero lower-right block.
-/

private lemma matrix_section (W : Matrix (Fin n) (Fin m) 𝕜) :
    ∃ L : Matrix (Fin m) (Fin n) 𝕜, W * L * W = W := by
  let f := W.mulVecLin
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨p,hp⟩ := f.range.subtype.exists_leftInverse_of_injective f.range.ker_subtype
  refine ⟨LinearMap.toMatrix' (g.comp p), ?_⟩
  apply Matrix.mulVecLin_injective
  rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, LinearMap.mulVecLin_toMatrix']
  apply LinearMap.ext
  intro v
  change f (g (p (f v))) = f v
  have hv : p (f v) = f.rangeRestrict v := DFunLike.congr_fun hp (f.rangeRestrict v)
  rw [hv]
  exact congrArg Subtype.val (DFunLike.congr_fun hg (f.rangeRestrict v))

/-- A direct solution of Z W* + W Z* = Y up to its complementary block.
The left and right factors may be rectangular. -/
lemma solve_column_variation (W : Matrix (Fin n) (Fin m) 𝕜)
    (L : Matrix (Fin m) (Fin n) 𝕜) (Y : HermMat 𝕜 n) :
    ∃ Z : Matrix (Fin n) (Fin m) 𝕜,
      Z * Wᴴ + W * Zᴴ = Y.1 - (1 - W * L) * Y.1 * (1 - W * L)ᴴ := by
  let A := W * L
  let R := Y.1 - (1 / 2 : ℝ) • (A * Y.1)
  refine ⟨R * Lᴴ, ?_⟩
  rw [Matrix.mul_assoc R, ← conjTranspose_mul, conjTranspose_mul R,
    conjTranspose_conjTranspose, ← Matrix.mul_assoc W]
  change R * Aᴴ + A * Rᴴ = Y.1 - (1 - A) * Y.1 * (1 - A)ᴴ
  dsimp only [R]
  rw [conjTranspose_sub, conjTranspose_smul, star_trivial, conjTranspose_mul A Y.1, Y.2.eq,
    Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_assoc A,
    sub_add_sub_comm, ← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul,
    conjTranspose_sub, conjTranspose_one, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
    Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc A]
  abel

lemma column_variation_iff (W : Matrix (Fin n) (Fin m) 𝕜) (Y : HermMat 𝕜 n) :
    (∃ Z : Matrix (Fin n) (Fin m) 𝕜, Z * Wᴴ + W * Zᴴ = Y.1) ↔
      ∀ u v, Wᴴ *ᵥ u = 0 → Wᴴ *ᵥ v = 0 → star u ⬝ᵥ Y.1 *ᵥ v = 0 := by
  constructor
  · rintro ⟨Z,hZ⟩ u v hu hv
    have hu' : star u ᵥ* W = 0 := by
      simpa only [star_mulVec, conjTranspose_conjTranspose, star_zero] using congrArg star hu
    rw [← hZ, add_mulVec, ← mulVec_mulVec, hv, mulVec_zero, zero_add, ← mulVec_mulVec,
      dotProduct_mulVec, hu', zero_dotProduct]
  · intro h
    obtain ⟨L,hL⟩ := matrix_section W
    let Q := 1 - W * L
    have hQ : Q * W = 0 := by rw [show Q = 1 - W * L from rfl, Matrix.sub_mul,
      Matrix.one_mul, hL, sub_self]
    have hk (j : Fin n) : Wᴴ *ᵥ (Qᴴ.col j) = 0 := by
      change (Wᴴ * Qᴴ).col j = 0
      rw [← conjTranspose_mul, hQ, conjTranspose_zero]
      rfl
    have hy : Q * Y.1 * Qᴴ = 0 := by
      ext i j
      have he := h _ _ (hk i) (hk j)
      have hi : star (Qᴴ.col i) = Q i := by ext k; simp
      rw [hi] at he
      rw [Matrix.mul_assoc]
      exact he
    obtain ⟨Z,hZ⟩ := solve_column_variation W L Y
    exact ⟨Z,hZ.trans (by rw [hy,sub_zero])⟩

/-- Exact image of the signed-frame derivative, for all nonzero real
coefficients. The statement also holds without column independence. -/
theorem fderiv_fixedWeightMap_range (a : Fin m → ℝ) (ha : ∀ i, a i ≠ 0)
    (X : Matrix (Fin n) (Fin m) 𝕜) :
    Set.range (fderiv ℝ (fixedWeightMap a) X) =
      {Y : HermMat 𝕜 n | ∀ u v, Xᴴ *ᵥ u = 0 → Xᴴ *ᵥ v = 0 → star u ⬝ᵥ Y.1 *ᵥ v = 0} := by
  let D := diagonal fun i => (a i : 𝕜)
  let W := X * D
  have hd : Dᴴ = D := (HermMat.diag (𝕜 := 𝕜) a).2
  have hu : IsUnit D := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, show D = diagonal _ from rfl, det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => RCLike.ofReal_ne_zero.mpr (ha i)
  have hk (u : Fin n → 𝕜) : Wᴴ *ᵥ u = 0 ↔ Xᴴ *ᵥ u = 0 := by
    rw [show W = X * D from rfl, conjTranspose_mul, hd, ← mulVec_mulVec]
    exact ⟨fun h => (mulVec_injective_iff_isUnit.mpr hu) (h.trans (mulVec_zero D).symm),
      fun h => by rw [h,mulVec_zero]⟩
  have he (Z : Matrix (Fin n) (Fin m) 𝕜) :
      (fderiv ℝ (fixedWeightMap a) X Z).1 = Z * Wᴴ + W * Zᴴ := by
    rw [fderiv_fixedWeightMap_apply, show W = X * D from rfl, conjTranspose_mul, hd,
      ← Matrix.mul_assoc Z]
  ext Y
  have h := column_variation_iff W Y
  simp_rw [hk] at h
  refine Iff.trans ?_ h
  exact ⟨fun ⟨Z,hZ⟩ => ⟨Z,(he Z).symm.trans (congrArg Subtype.val hZ)⟩,
    fun ⟨Z,hZ⟩ => ⟨Z,HermMat.ext ((he Z).trans hZ)⟩⟩

/-- A basis-free compression test. If the columns of U span the
orthogonal complement of the frame, the vanishing block is U* Y U. -/
theorem fderiv_fixedWeightMap_range_block {r : ℕ} (a : Fin m → ℝ)
    (ha : ∀ i, a i ≠ 0) (X : Matrix (Fin n) (Fin m) 𝕜)
    (U : Matrix (Fin n) (Fin r) 𝕜)
    (hU : LinearMap.range U.mulVecLin = LinearMap.ker Xᴴ.mulVecLin) :
    Set.range (fderiv ℝ (fixedWeightMap a) X) =
      {Y : HermMat 𝕜 n | Uᴴ * Y.1 * U = 0} := by
  rw [fderiv_fixedWeightMap_range a ha X]
  ext Y
  constructor
  · intro h
    have hk (i : Fin r) : Xᴴ *ᵥ (U.col i) = 0 := by
      change U.col i ∈ LinearMap.ker Xᴴ.mulVecLin
      rw [← hU]
      exact ⟨Pi.single i 1,by simp [mulVec_single]⟩
    change Uᴴ * Y.1 * U = 0
    rw [Matrix.mul_assoc]
    ext i j
    exact h _ _ (hk i) (hk j)
  · intro h u v hu hv
    change Uᴴ * Y.1 * U = 0 at h
    change u ∈ LinearMap.ker Xᴴ.mulVecLin at hu
    change v ∈ LinearMap.ker Xᴴ.mulVecLin at hv
    rw [← hU] at hu hv
    obtain ⟨s,rfl⟩ := hu
    obtain ⟨t,rfl⟩ := hv
    rw [mulVecLin_apply,mulVecLin_apply,star_mulVec,← dotProduct_mulVec,mulVec_mulVec,
      mulVec_mulVec, h, zero_mulVec,dotProduct_zero]

end StructureCompetition.RankOneAtom
