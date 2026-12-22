module

public import StructureCompetition.Symmetric.RawSquareTangent

@[expose] public section
open scoped Matrix Matrix.Norms.Elementwise Topology
open Filter Matrix
namespace StructureCompetition.RankOneAtom
open HermMat
variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-! The submersion assertion at square frames in the raw model. -/

/-- The defect of the column variations is exactly the block on zero
weights. With at most one zero its only possible entry is diagonal and
real, and varying that weight produces the entry. -/
private lemma diagonal_weight_variation (a : Fin n → ℝ) (hs : {i | a i = 0}.Subsingleton)
    (B : HermMat 𝕜 n) :
    ∃ (Z : Matrix (Fin n) (Fin n) 𝕜) (b : Fin n → ℝ),
      Z * diagonal (fun i => (a i : 𝕜)) +
      diagonal (fun i => (a i : 𝕜)) * Zᴴ + diagonal (fun i => (b i : 𝕜)) = B.1 ∧
      ∀ i, a i ≠ 0 → b i = 0 := by
  let D := diagonal fun i => (a i : 𝕜)
  let L := diagonal fun i => (a i : 𝕜)⁻¹
  let b := fun i => if a i = 0 then RCLike.re (B.1 i i) else 0
  let e := fun i => if a i = 0 then (1 : 𝕜) else 0
  have hd : Dᴴ = D := (HermMat.diag (𝕜 := 𝕜) a).2
  have he : 1 - D * L = diagonal e := by
    dsimp only [D,L]
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst j
      by_cases hi : a i = 0
      · simp [hi,e]
      · simp [hi,e]
    simp [h]
  have he' : (diagonal e)ᴴ = diagonal e := by
    rw [diagonal_conjTranspose]
    congr 1
    ext i
    simp [e]
  have hb : (1 - D * L) * B.1 * (1 - D * L)ᴴ = diagonal (fun i => (b i : 𝕜)) := by
    rw [he,he']
    ext i j
    rw [mul_diagonal,diagonal_mul,diagonal_apply]
    by_cases hi : a i = 0
    · by_cases hj : a j = 0
      · have hij := hs hi hj
        subst j
        simp [hi,b,e,RCLike.conj_eq_iff_re.mp (B.2.apply i i)]
      simp [hi,hj,e,show i ≠ j from fun h => hj (h ▸ hi)]
    simp [hi,b,e]
  obtain ⟨Z,hZ⟩ := solve_column_variation D L B
  rw [hd,hb] at hZ
  exact ⟨Z,b,(sub_eq_iff_eq_add.mp hZ.symm).symm, fun i hi => by simp [b,hi]⟩

/-- The required column perturbations are expressed in the original
frame, and every nonzero weight can be held fixed to first order. -/
theorem raw_square_tangent_lift {P : Raw 𝕜 n n}
    (hind : LinearIndependent 𝕜 (fun i => (P i).2))
    (hs : {i | (P i).1 = 0}.Subsingleton) (Y : HermMat 𝕜 n) :
    ∃ V, fderiv ℝ rawMap P V = Y ∧ ∀ i, (P i).1 ≠ 0 → (V i).1 = 0 := by
  let F := frame P
  let a := fun i => (P i).1
  let D := diagonal fun i => (a i : 𝕜)
  have hd : IsUnit F.det := isUnit_iff_ne_zero.mpr ((raw_square_det_iff P).mp hind)
  let B := conjHerm F⁻¹ Y
  obtain ⟨Z,b,hZ,hb⟩ := diagonal_weight_variation a hs B
  let V : Raw 𝕜 n n := fun i => (b i, (F * Z).col i)
  refine ⟨V,?_,hb⟩
  apply HermMat.ext
  rw [fderiv_rawMap_apply]
  change F * Z * D * Fᴴ + F * D * (F * Z)ᴴ +
    F * diagonal (fun i => (b i : 𝕜)) * Fᴴ = Y.1
  calc
    _ = F * (Z * D + D * Zᴴ + diagonal (fun i => (b i : 𝕜))) * Fᴴ := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, conjTranspose_mul]
    _ = F * B.1 * Fᴴ := by rw [hZ]
    _ = Y.1 := by
      dsimp only [B]
      rw [conjHerm_coe, ← Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hd,
        Matrix.mul_assoc, ← conjTranspose_mul, mul_nonsing_inv _ hd, conjTranspose_one,
        Matrix.mul_one]

/-- Surjectivity of the actual real derivative, including the one-zero case. -/
theorem fderiv_raw_square_surjective {P : Raw 𝕜 n n}
    (hind : LinearIndependent 𝕜 (fun i => (P i).2))
    (hs : {i | (P i).1 = 0}.Subsingleton) :
    Function.Surjective (fderiv ℝ rawMap P) := by
  intro Y
  obtain ⟨V,hV,-⟩ := raw_square_tangent_lift hind hs Y
  exact ⟨V,hV⟩

/-- Including changes of weights cannot create a block on the orthogonal
complement of all the columns. -/
lemma fderiv_rawMap_zero_block {m : ℕ} (P V : Raw 𝕜 n m) {u v : Fin n → 𝕜}
    (hu : (frame P)ᴴ *ᵥ u = 0) (hv : (frame P)ᴴ *ᵥ v = 0) :
    star u ⬝ᵥ (fderiv ℝ rawMap P V).1 *ᵥ v = 0 := by
  have h : star u ᵥ* frame P = 0 := by
    simpa only [star_mulVec,conjTranspose_conjTranspose,star_zero] using congrArg star hu
  rw [fderiv_rawMap_apply, add_mulVec, add_mulVec, ← mulVec_mulVec, hv,
    mulVec_zero, zero_add, ← mulVec_mulVec _ _ (frame P)ᴴ, hv, mulVec_zero, add_zero,
    ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, h, zero_dotProduct]

open scoped ComplexOrder in
private lemma surjective_derivative_frame {P : Raw 𝕜 n n}
    (hs : Function.Surjective (fderiv ℝ rawMap P)) : IsUnit (frame P) := by
  obtain ⟨V,hV⟩ := hs ⟨1,Matrix.isHermitian_one⟩
  apply (isUnit_conjTranspose _).mp
  apply mulVec_injective_iff_isUnit.mp
  intro u v huv
  have h : (frame P)ᴴ *ᵥ (u - v) = 0 := by rw [mulVec_sub,huv,sub_self]
  have hz := fderiv_rawMap_zero_block P V h h
  rw [hV] at hz
  change star (u-v) ⬝ᵥ (1 : Matrix (Fin n) (Fin n) 𝕜) *ᵥ (u-v) = 0 at hz
  rwa [one_mulVec, dotProduct_star_self_eq_zero, sub_eq_zero] at hz

/-- The converse is also true. A derivative through a square frame can
supply all perturbations precisely at the robust points. -/
theorem fderiv_raw_square_surjective_iff (P : Raw 𝕜 n n) :
    Function.Surjective (fderiv ℝ rawMap P) ↔ P ∈ robustLocus rawMap := by
  rw [raw_square_robust_iff]
  refine ⟨fun hs => ?_, fun h => fderiv_raw_square_surjective h.1 h.2⟩
  have hF := surjective_derivative_frame hs
  refine ⟨linearIndependent_col_iff_isUnit.mpr hF, ?_⟩
  let F := frame P
  let D := diagonal fun i => ((P i).1 : 𝕜)
  let B := rankOne (fun _ : Fin n => (1 : 𝕜))
  obtain ⟨V,hV⟩ := hs (conjHerm F B)
  let E := diagonal fun i => ((V i).1 : 𝕜)
  let Z := F⁻¹ * frame V
  have hZ : F * Z = frame V := mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp hF)
  have he : Z * D + D * Zᴴ + E = B.1 := by
    apply hF.mul_left_cancel
    apply ((isUnit_conjTranspose _).mpr hF).mul_right_cancel
    change F * (Z * D + D * Zᴴ + E) * Fᴴ = (conjHerm F B).1
    rw [← hV,fderiv_rawMap_apply]
    change _ = frame V * D * Fᴴ + F * D * (frame V)ᴴ + F * E * Fᴴ
    rw [← hZ]
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc,conjTranspose_mul]
  intro i hi j hj
  by_contra hij
  change (P i).1 = 0 at hi
  change (P j).1 = 0 at hj
  have hh := congrArg (fun M : Matrix (Fin n) (Fin n) 𝕜 => M i j) he
  simp [D,E,B,hij,hi,hj] at hh

end StructureCompetition.RankOneAtom
