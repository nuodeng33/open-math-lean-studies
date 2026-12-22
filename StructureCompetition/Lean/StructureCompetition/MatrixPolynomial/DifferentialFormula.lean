module

public import StructureCompetition.MatrixPolynomial.DifferentialFrame

/-! Polynomial functional calculus as a strictly differentiable real map on the Hermitian subspace. -/
@[expose] public section
namespace StructureCompetition.MatrixPolynomial

open scoped Matrix Matrix.Norms.L2Operator
open Polynomial Filter Topology

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) 𝕜
local notation "Herm" => (hermitianSubmodule 𝕜 n)
noncomputable section

attribute [local instance] matrixRealAlgebra

theorem raw_differential (A : hermitianSubmodule 𝕜 n)
    (U : Matrix.unitaryGroup (Fin n) 𝕜) (d : Fin n → ℝ)
    (he : eigenFrame U A.val = Matrix.diagonal (fun i => (d i:𝕜))) (p : ℝ[X]) :
    ∃ L : Herm →L[ℝ] Mat, HasStrictFDerivAt (polynomialMatrix p) L A ∧
      ∀ B : Herm, ∀ i j, eigenFrame U (L B) i j =
        (spectralSlope p (d i) (d j):𝕜) * eigenFrame U B.val i j := by
  induction p using Polynomial.induction_on with
  | C a =>
    refine ⟨0,?_,?_⟩
    · have e : (polynomialMatrix (C a) : Herm → Mat) =
          fun _ => algebraMap 𝕜 Mat (algebraMap ℝ 𝕜 a) := by
        funext B
        simp [polynomialMatrix]
      rw [e]
      exact hasStrictFDerivAt_const _ _
    · intro B i j
      simp [eigenFrame,slope_const]
  | add p q hp hq =>
    obtain ⟨L,hL,hp⟩ := hp
    obtain ⟨M,hM,hq⟩ := hq
    refine ⟨L+M,?_,?_⟩
    · have e : (polynomialMatrix (p+q) : Herm → Mat) = polynomialMatrix p + polynomialMatrix q := by
        funext B
        simp [polynomialMatrix]
      rw [e]
      exact hL.add hM
    · intro B i j
      change eigenFrame U (L B + M B) i j = _
      rw [frame_add,Matrix.add_apply,hp,hq,slope_add,RCLike.ofReal_add,add_mul]
  | monomial k a ih =>
    let p := C a * X^k
    let E := (hermitianSubmodule 𝕜 n).subtypeL
    obtain ⟨L,hL,hp⟩ := ih
    have hE : HasStrictFDerivAt (fun B : Herm => (B.val:Mat)) E A := E.hasStrictFDerivAt
    have h := HasStrictFDerivAt.mul' (𝕜 := ℝ) (E := Herm) (𝔸 := Mat) hL hE
    rw [pow_succ,← mul_assoc]
    have e : (polynomialMatrix (p*X) : Herm → Mat) = polynomialMatrix p * (fun B : Herm => B.val) := by
      funext B
      simp [polynomialMatrix]
    refine ⟨polynomialMatrix p A • E + MulOpposite.op A.val • L,?_,?_⟩
    · rw [e]
      exact h
    intro B i j
    change eigenFrame U (polynomialMatrix p A * B.val + L B * A.val) i j = _
    rw [frame_add,Matrix.add_apply,frame_mul,frame_mul,he,frame_polynomial he p,
      Matrix.diagonal_mul,Matrix.mul_diagonal,hp,slope_step,RCLike.ofReal_add,RCLike.ofReal_mul]
    dsimp only [p]
    ring

/-- The original selfadjoint matrix map, viewed as a map of real normed spaces. -/
def realMatrixMap (P : OddPosLeadPoly) (A : Herm) : Herm :=
  ⟨polynomialMatrix P.p A,(matPoly P (𝕜 := 𝕜) (n := n) ⟨A.val,A.property⟩).property⟩

theorem real_differential (P : OddPosLeadPoly) (A : hermitianSubmodule 𝕜 n)
    (U : Matrix.unitaryGroup (Fin n) 𝕜) (d : Fin n → ℝ)
    (he : eigenFrame U A.val = Matrix.diagonal (fun i => (d i:𝕜))) :
    HasStrictFDerivAt (realMatrixMap P) (fderiv ℝ (realMatrixMap P) A) A ∧
    ∀ B : Herm, ∀ i j, eigenFrame U (fderiv ℝ (realMatrixMap P) A B).val i j =
      (spectralSlope P.p (d i) (d j):𝕜) * eigenFrame U B.val i j := by
  obtain ⟨L,hL,hf⟩ := raw_differential A U d he P.p
  let E := (hermitianSubmodule 𝕜 n).subtypeL
  obtain ⟨g,hg⟩ := E.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (show Function.Injective E.toLinearMap from
      fun _ _ h => Subtype.ext h))
  let G := g.toContinuousLinearMap
  have hge (B : Herm) : G (E B) = B := LinearMap.congr_fun hg B
  have he' : (fun B => G (polynomialMatrix P.p B)) = realMatrixMap P := by
    funext B
    exact hge (realMatrixMap P B)
  have hg' := G.hasStrictFDerivAt.comp A hL
  rw [he'] at hg'
  have hd : HasStrictFDerivAt (realMatrixMap P) (fderiv ℝ (realMatrixMap P) A) A := by
    rw [hg'.hasFDerivAt.fderiv]
    exact hg'
  have hu : E.comp (fderiv ℝ (realMatrixMap P) A) = L :=
    (E.hasStrictFDerivAt.comp A hd).hasFDerivAt.unique hL.hasFDerivAt
  refine ⟨hd,?_⟩
  intro B i j
  rw [← hu] at hf
  exact hf B i j

end

end StructureCompetition.MatrixPolynomial
