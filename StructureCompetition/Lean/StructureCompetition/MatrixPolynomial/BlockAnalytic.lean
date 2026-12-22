module

public import StructureCompetition.MatrixPolynomial.DifferentialCriterion
public import StructureCompetition.MatrixPolynomial.BlockComposition
public import Mathlib.Analysis.Analytic.Constructions

/-! Real analyticity of the full ordered block map and its derivative. -/
@[expose] public section
namespace StructureCompetition.MatrixPolynomial

open scoped Matrix Matrix.Norms.L2Operator
open Polynomial Filter Topology

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) 𝕜
local notation "Herm" => (hermitianSubmodule 𝕜 n)
noncomputable section

attribute [local instance] matrixRealAlgebra

theorem polynomialMatrix_analytic (p : ℝ[X]) (A : hermitianSubmodule 𝕜 n) :
    AnalyticAt ℝ (polynomialMatrix p) A := by
  induction p using Polynomial.induction_on with
  | C a =>
    have he : (polynomialMatrix (C a) : Herm → Mat) =
        fun _ => algebraMap 𝕜 Mat (algebraMap ℝ 𝕜 a) := by
      funext B
      simp [polynomialMatrix]
    rw [he]
    exact analyticAt_const
  | add p q hp hq =>
    have he : (polynomialMatrix (p+q) : Herm → Mat) = polynomialMatrix p + polynomialMatrix q := by
      funext B
      simp [polynomialMatrix]
    rw [he]
    exact hp.add hq
  | monomial k a ih =>
    let E := (hermitianSubmodule 𝕜 n).subtypeL
    have he : (polynomialMatrix (C a * X^(k+1)) : Herm → Mat) =
        polynomialMatrix (C a * X^k) * (fun B : Herm => B.val) := by
      funext B
      simp [polynomialMatrix,pow_succ,mul_assoc]
    rw [he]
    exact ih.mul (E.analyticAt _)

theorem realMatrix_analytic (P : OddPosLeadPoly) (A : hermitianSubmodule 𝕜 n) :
    AnalyticAt ℝ (realMatrixMap P) A := by
  let E := (hermitianSubmodule 𝕜 n).subtypeL
  obtain ⟨g,hg⟩ := E.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (show Function.Injective E.toLinearMap from
      fun _ _ h => Subtype.ext h))
  let G := g.toContinuousLinearMap
  have he : G ∘ (polynomialMatrix P.p : Herm → Mat) = realMatrixMap P :=
    funext fun B => LinearMap.congr_fun hg (realMatrixMap P B)
  rw [← he]
  exact (G.analyticAt _).comp (polynomialMatrix_analytic P.p A)

variable {ι : Type*}

abbrev BlockSpace (𝕜 : Type*) [RCLike 𝕜] (d : ι → ℕ) :=
  (i : ι) → ↥(hermitianSubmodule 𝕜 (d i))

def realBlockMap {d : ι → ℕ} (P : ι → OddPosLeadPoly) (A : BlockSpace 𝕜 d) :
    BlockSpace 𝕜 d := fun i => realMatrixMap (P i) (A i)

variable {d : ι → ℕ} (P : ι → OddPosLeadPoly)

theorem realBlockMap_apply (A : ∀ i, HermitianMat 𝕜 (d i)) :
    realBlockMap P (fun i => asHerm (A i)) = fun i => asHerm (blockMap 𝕜 d P A i) := rfl

variable [Fintype ι]

theorem block_analytic (A : BlockSpace 𝕜 d) : AnalyticAt ℝ (realBlockMap P) A := by
  refine AnalyticAt.pi (f := fun i (B : BlockSpace 𝕜 d) => realMatrixMap (P i) (B i)) ?_
  intro i
  let E : BlockSpace 𝕜 d →L[ℝ] hermitianSubmodule 𝕜 (d i) := ContinuousLinearMap.proj i
  exact (realMatrix_analytic (P i) (E A)).comp (E.analyticAt A)

theorem block_derivative (A B : BlockSpace 𝕜 d) (i : ι) :
    fderiv ℝ (realBlockMap P) A B i =
      fderiv ℝ (realMatrixMap (P i)) (A i) (B i) := by
  let E : BlockSpace 𝕜 d →L[ℝ] hermitianSubmodule 𝕜 (d i) := ContinuousLinearMap.proj i
  have h := E.hasFDerivAt.comp A (block_analytic P A).differentiableAt.hasFDerivAt
  have h' := (realMatrix_analytic (P i) (E A)).differentiableAt.hasFDerivAt.comp A E.hasFDerivAt
  exact DFunLike.congr_fun (h.unique h') B

theorem block_regular_iff (A : ∀ i, HermitianMat 𝕜 (d i)) :
    Function.Bijective (fderiv ℝ (realBlockMap P) (fun i => asHerm (A i))) ↔
      ∀ i, regularAt (P i) (A i) := by
  let a := fun i => asHerm (A i)
  let D := fderiv ℝ (realBlockMap P) a
  let L := fun i => fderiv ℝ (realMatrixMap (P i)) (a i)
  have he (B : BlockSpace 𝕜 d) (i : ι) : D B i = L i (B i) := block_derivative P a B i
  constructor
  · intro h i
    have hs : Function.Surjective (L i) := by
      classical
      intro y
      obtain ⟨x,hx⟩ := h.2 (Pi.single i y)
      exact ⟨x i,(he x i).symm.trans ((congrFun hx i).trans (Pi.single_eq_same _ _))⟩
    exact ⟨(LinearMap.injective_iff_surjective (f := (L i).toLinearMap)).mpr hs,hs⟩
  intro h
  have hi : Function.Injective D := by
    intro x y hxy
    funext i
    exact (h i).1 ((he x i).symm.trans ((congrFun hxy i).trans (he y i)))
  exact ⟨hi,(LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp hi⟩

end

end StructureCompetition.MatrixPolynomial
