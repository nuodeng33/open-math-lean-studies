import IsoFrame
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

namespace IsoFrame.Marked

open Matrix

abbrev Index := (Fin 2 ⊕ Fin 2) ⊕ (Fin 8 ⊕ Fin 8)
abbrev R := Index → ℤ

def U : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]

/-- The integral complement of the distinguished hyperbolic plane in the K3 marking. -/
def gram : Matrix Index Index ℤ :=
  fromBlocks (fromBlocks U 0 0 U) 0 0
    (fromBlocks (-(CartanMatrix.E 8)) 0 0 (-(CartanMatrix.E 8)))

noncomputable def pair : R →ₗ[ℤ] R →ₗ[ℤ] ℤ := gram.toBilin'

theorem rank_R : Module.finrank ℤ R = 20 := by
  rw [Module.finrank_pi]
  simp [Index]

theorem gram_symm : gram.IsSymm := by
  have hu : U.IsSymm := by decide
  have he := (CartanMatrix.E_isSymm 8).neg
  exact (hu.fromBlocks (transpose_zero) hu).fromBlocks (transpose_zero)
    (he.fromBlocks (transpose_zero) he)

theorem gram_det : gram.det = 1 := by
  have hu : U.det = -1 := by rw [U, det_fin_two_of]; decide
  simp only [gram, det_fromBlocks_zero₂₁, hu, det_neg, Fintype.card_fin, CartanMatrix.E₈_det]
  decide

theorem pair_apply (x y : R) : pair x y = x ⬝ᵥ gram *ᵥ y :=
  Matrix.toBilin'_apply' gram x y

theorem pair_symm (x y : R) : pair x y = pair y x := by
  rw [pair_apply, pair_apply, gram_symm.dotProduct_mulVec_comm]

private theorem bijective_of_gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (hs : M.IsSymm) (hd : IsUnit M.det) :
    Function.Bijective M.toBilin' := by
  have hu := M.isUnit_iff_isUnit_det.mpr hd
  have test (x : ι → ℤ) (i : ι) : M.toBilin' x (Pi.single i 1) = (M *ᵥ x) i := by
    rw [Matrix.toBilin'_apply', hs.dotProduct_mulVec_comm, single_dotProduct, one_mul]
  constructor
  · intro x y hxy
    apply mulVec_injective_of_isUnit hu
    funext i
    rw [← test, ← test, hxy]
  · intro f
    obtain ⟨x, hx⟩ := mulVec_surjective_iff_isUnit.mpr hu (fun i => f (Pi.single i 1))
    refine ⟨x, (Pi.basisFun ℤ ι).ext fun i => ?_⟩
    rw [Pi.basisFun_apply, test, hx]

theorem gram_unit : IsUnit gram.det := by rw [gram_det]; exact isUnit_one

theorem pair_bijective : Function.Bijective pair :=
  bijective_of_gram gram gram_symm gram_unit

theorem pair_surjective : Function.Surjective pair := pair_bijective.surjective

/-- The coefficient matrix of the inverse tensor in this integral basis. -/
noncomputable def q : R →ₗ[ℤ] R →ₗ[ℤ] ℤ := (gram⁻¹).toBilin'

theorem q_symm (x y : R) : q x y = q y x := by
  simp only [q, Matrix.toBilin'_apply']
  exact gram_symm.inv.dotProduct_mulVec_comm

theorem q_bijective : Function.Bijective q := by
  apply bijective_of_gram _ gram_symm.inv
  exact isUnit_of_mul_isUnit_left (by rw [det_nonsing_inv_mul_det gram gram_unit]; exact isUnit_one :
    IsUnit ((gram⁻¹).det * gram.det))

theorem q_surjective : Function.Surjective q := q_bijective.surjective

/-- The inverse Gram tensor evaluated on two covectors obtained by intersection. -/
theorem inverse_evaluation (x y : R) :
    (gram *ᵥ x) ⬝ᵥ gram⁻¹ *ᵥ (gram *ᵥ y) = pair x y := by
  rw [mulVec_mulVec, gram.nonsing_inv_mul gram_unit, one_mulVec, dotProduct_comm,
    pair_symm, pair_apply]

theorem q_read (x y : R) : q (gram *ᵥ x) (gram *ᵥ y) = pair x y := by
  rw [q, Matrix.toBilin'_apply']
  exact inverse_evaluation x y

private theorem even_from_diag {ι : Type*} [Fintype ι] (M : Matrix ι ι ℤ)
    (hs : M.IsSymm) (hd : ∀ i, Even (M i i)) (x : ι → ℤ) :
    Even (x ⬝ᵥ M *ᵥ x) := by
  classical
  let e := Fintype.equivFin ι
  let D : Matrix ι ι ℤ := Matrix.of fun i j =>
    if i = j then (hd i).choose else if e i < e j then M i j else 0
  have h : M = D + Dᵀ := by
    ext i j
    rw [Matrix.add_apply, Matrix.transpose_apply]
    rcases eq_or_ne i j with rfl | hij
    · simpa [D] using (hd i).choose_spec
    rcases lt_or_gt_of_ne (e.injective.ne hij) with h | h
    · simp [D, hij, hij.symm, h, h.not_gt]
    · simp [D, hij, hij.symm, h, h.not_gt, hs.apply i j]
  refine ⟨x ⬝ᵥ D *ᵥ x, ?_⟩
  rw [h, add_mulVec, dotProduct_add, dotProduct_transpose_mulVec]

theorem pair_even (x : R) : Even (pair x x) := by
  rw [pair_apply]
  apply even_from_diag gram gram_symm
  have hu : ∀ i, U i i = 0 := by decide
  have he (i : Fin 8) : (-(CartanMatrix.E 8)) i i = -2 :=
    congrArg Neg.neg (CartanMatrix.E_diag 8 i)
  rintro ((i|i)|(i|i)) <;> simp only [gram, fromBlocks_apply₁₁, fromBlocks_apply₂₂,
    hu, he]
  · exact ⟨0, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨-1, rfl⟩
  · exact ⟨-1, rfl⟩

theorem q_even (x : R) : Even (q x x) := by
  obtain ⟨y, rfl⟩ := mulVec_surjective_iff_isUnit.mpr
    (gram.isUnit_iff_isUnit_det.mpr gram_unit) x
  rw [q_read]
  exact pair_even y

theorem exists_frame {J : Type*} [Fintype J] [DecidableEq J] (hs : Fintype.card J ≤ 10) :
    ∃ a b : J → R, (∀ i k, pair (a i) (b k) = if i = k then 1 else 0) ∧
      (∀ i k, i ≠ k → pair (a i) (a k) = 0) :=
  IsoFrame.exists_frame pair pair_symm pair_surjective rank_R hs

theorem exists_q_frame {J : Type*} [Fintype J] [DecidableEq J] (hs : Fintype.card J ≤ 10) :
    ∃ a b : J → R, (∀ i k, q (a i) (b k) = if i = k then 1 else 0) ∧
      (∀ i k, i ≠ k → q (a i) (a k) = 0) :=
  IsoFrame.exists_frame q q_symm q_surjective rank_R hs

end IsoFrame.Marked
