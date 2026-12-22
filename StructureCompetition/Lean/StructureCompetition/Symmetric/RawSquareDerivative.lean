module

public import StructureCompetition.Symmetric.RawSquareObstruction
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.LinearAlgebra.Matrix.Bilinear

@[expose] public section
open scoped Matrix Matrix.Norms.Elementwise Topology
open Filter Matrix
namespace StructureCompetition.RankOneAtom
open HermMat
variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}

/-! Real Fréchet derivatives in both fields.

The signed frame map is defined on rectangular matrices, without requiring
a choice of coordinates on the singular cone of individual atoms. All
derivatives into the self-adjoint space use its actual subspace topology.
-/

private noncomputable def matrixProductCLM (𝕜 : Type*) [RCLike 𝕜] (a b c : ℕ) :
    Matrix (Fin a) (Fin b) 𝕜 →L[ℝ] Matrix (Fin b) (Fin c) 𝕜 →L[ℝ]
      Matrix (Fin a) (Fin c) 𝕜 :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (mulLinearMap ℝ))

private noncomputable def frameCLM (𝕜 : Type*) [RCLike 𝕜] (n m : ℕ) :
    Raw 𝕜 n m →L[ℝ] Matrix (Fin n) (Fin m) 𝕜 :=
  LinearMap.toContinuousLinearMap {
    toFun := frame
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private noncomputable def adjointFrameCLM (𝕜 : Type*) [RCLike 𝕜] (n m : ℕ) :
    Raw 𝕜 n m →L[ℝ] Matrix (Fin m) (Fin n) 𝕜 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun P => (frame P)ᴴ
    map_add' := fun P Q => conjTranspose_add (frame P) (frame Q)
    map_smul' := fun a P => by
      change (a • frame P)ᴴ = a • (frame P)ᴴ
      rw [conjTranspose_smul, star_trivial] }

private noncomputable def weightCLM (𝕜 : Type*) [RCLike 𝕜] (n m : ℕ) :
    Raw 𝕜 n m →L[ℝ] Matrix (Fin m) (Fin m) 𝕜 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun P => diagonal (fun j => ((P j).1 : 𝕜))
    map_add' := fun P Q => by
      rw [diagonal_add]
      simp
    map_smul' := fun a P => by
      rw [← diagonal_smul]
      congr 1
      funext i
      change ((a * (P i).1 : ℝ) : 𝕜) = a • ((P i).1 : 𝕜)
      rw [RCLike.ofReal_mul, RCLike.real_smul_eq_coe_mul] }

private lemma ambient_raw_derivative (P : Raw 𝕜 n m) :
    ∃ d : Raw 𝕜 n m →L[ℝ] Matrix (Fin n) (Fin n) 𝕜,
      HasFDerivAt (fun Q => (rawMap Q).1) d P ∧
      ∀ V, d V =
        frame P * diagonal (fun j => ((P j).1 : 𝕜)) * (frame V)ᴴ +
          (frame P * diagonal (fun j => ((V j).1 : 𝕜)) +
            frame V * diagonal (fun j => ((P j).1 : 𝕜))) * (frame P)ᴴ := by
  have h₁ := (matrixProductCLM 𝕜 n m m).hasFDerivAt_of_bilinear
    ((frameCLM 𝕜 n m).hasFDerivAt (x := P)) (weightCLM 𝕜 n m).hasFDerivAt
  have h₂ := (matrixProductCLM 𝕜 n m n).hasFDerivAt_of_bilinear h₁
    (adjointFrameCLM 𝕜 n m).hasFDerivAt
  exact ⟨_, h₂.congr_of_eventuallyEq (Eventually.of_forall fun Q => raw_factor Q), fun _ => rfl⟩

/-- As a real map the unrestricted weighted sum is differentiable everywhere. -/
theorem differentiable_rawMap :
    Differentiable ℝ (rawMap (𝕜 := 𝕜) (n := n) (m := m)) := by
  intro P
  obtain ⟨d,hd,-⟩ := ambient_raw_derivative P
  let S := hermSubmodule 𝕜 n
  obtain ⟨π,hπ⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  let p := LinearMap.toContinuousLinearMap π
  have he (Y : HermMat 𝕜 n) : p Y.1 = Y := by
    exact DFunLike.congr_fun hπ Y
  have hh := p.hasFDerivAt.comp P hd
  exact (hh.congr_of_eventuallyEq (f₁ := rawMap)
    (Eventually.of_forall fun Q => (he (rawMap Q)).symm)).differentiableAt

/-- The three terms are the column variation, its adjoint, and the weight variation. -/
theorem fderiv_rawMap_apply (P V : Raw 𝕜 n m) :
    (fderiv ℝ rawMap P V).1 =
      frame V * diagonal (fun j => ((P j).1 : 𝕜)) * (frame P)ᴴ +
      frame P * diagonal (fun j => ((P j).1 : 𝕜)) * (frame V)ᴴ +
      frame P * diagonal (fun j => ((V j).1 : 𝕜)) * (frame P)ᴴ := by
  obtain ⟨d,hd,hV⟩ := ambient_raw_derivative P
  have h := (hermSubmodule 𝕜 n).subtypeL.hasFDerivAt.comp P
    (differentiable_rawMap P).hasFDerivAt
  have he : (fderiv ℝ rawMap P V).1 = d V := DFunLike.congr_fun (h.unique hd) V
  rw [he,hV,Matrix.add_mul]
  abel

/-- Fixed real coefficients, including all diagonal sign matrices. -/
noncomputable def fixedWeightMap (a : Fin m → ℝ) (X : Matrix (Fin n) (Fin m) 𝕜) :
    HermMat 𝕜 n := rawMap fun i => (a i, X.col i)

lemma fixedWeightMap_coe (a : Fin m → ℝ) (X : Matrix (Fin n) (Fin m) 𝕜) :
    (fixedWeightMap a X).1 = X * diagonal (fun i => (a i : 𝕜)) * Xᴴ :=
  raw_factor (fun i => (a i, X.col i))

private noncomputable def varyColumnsCLM (𝕜 : Type*) [RCLike 𝕜] (n m : ℕ) :
    Matrix (Fin n) (Fin m) 𝕜 →L[ℝ] Raw 𝕜 n m :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X i => (0, X.col i)
    map_add' := fun X Y => by
      funext i
      exact Prod.ext (zero_add _).symm rfl
    map_smul' := fun c X => by
      funext i
      exact Prod.ext (smul_zero c).symm rfl }

private lemma fixedWeightMap_derivative (a : Fin m → ℝ) (X : Matrix (Fin n) (Fin m) 𝕜) :
    HasFDerivAt (fixedWeightMap a)
      ((fderiv ℝ rawMap (fun i => (a i, X.col i))).comp (varyColumnsCLM 𝕜 n m)) X := by
  let w : Raw 𝕜 n m := fun i => (a i, 0)
  have h : HasFDerivAt (fun Z : Matrix (Fin n) (Fin m) 𝕜 => fun i => (a i, Z.col i))
      (varyColumnsCLM 𝕜 n m) X := by
    apply ((varyColumnsCLM 𝕜 n m).hasFDerivAt.const_add w).congr_of_eventuallyEq
    apply Eventually.of_forall
    intro Z
    funext i
    exact Prod.ext (add_zero _).symm (zero_add _).symm
  exact (differentiable_rawMap (fun i => (a i, X.col i))).hasFDerivAt.comp X h

theorem differentiable_fixedWeightMap (a : Fin m → ℝ) :
    Differentiable ℝ (fixedWeightMap (𝕜 := 𝕜) (n := n) a) :=
  fun X => (fixedWeightMap_derivative a X).differentiableAt

/-- SYMMETRIC §1, the actual real derivative Z J X* + X J Z* of X J X*. -/
theorem fderiv_fixedWeightMap_apply (a : Fin m → ℝ) (X Z : Matrix (Fin n) (Fin m) 𝕜) :
    (fderiv ℝ (fixedWeightMap a) X Z).1 =
      Z * diagonal (fun i => (a i : 𝕜)) * Xᴴ + X * diagonal (fun i => (a i : 𝕜)) * Zᴴ := by
  rw [(fixedWeightMap_derivative a X).fderiv, ContinuousLinearMap.comp_apply,
    fderiv_rawMap_apply]
  change _ + _ + X * diagonal (fun _ : Fin m => ((0 : ℝ) : 𝕜)) * Xᴴ = _
  rw [RCLike.ofReal_zero, diagonal_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  rfl

end StructureCompetition.RankOneAtom
