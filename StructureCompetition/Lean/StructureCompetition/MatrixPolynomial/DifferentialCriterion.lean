module

public import StructureCompetition.MatrixPolynomial.DifferentialFormula
public import StructureCompetition.MatrixPolynomial.CubeHomeomorph
public import Mathlib.Analysis.Calculus.DerivativeTest

/-! Regularity of the differential, simple folds and stationary inflections. -/
@[expose] public section
namespace StructureCompetition.MatrixPolynomial

open scoped Matrix Matrix.Norms.L2Operator
open Polynomial Filter Topology

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) 𝕜
local notation "Herm" => (hermitianSubmodule 𝕜 n)
noncomputable section

attribute [local instance] matrixRealAlgebra

def asHerm (A : HermitianMat 𝕜 n) : Herm := ⟨A.val,A.property⟩

lemma realMatrixMap_apply (P : OddPosLeadPoly) (A : HermitianMat 𝕜 n) :
    realMatrixMap P (asHerm A) = asHerm (matPoly P A) := rfl

lemma spectral_frame (A : HermitianMat 𝕜 n) :
    eigenFrame A.sortedUnitary (asHerm A).val =
      Matrix.diagonal (fun i => (A.sortedEig i:𝕜)) := by
  have he : A.val = A.sortedUnitary.val * (HermitianMat.diag (𝕜 := 𝕜) A.sortedEig).val *
      A.sortedUnitary.valᴴ := congrArg Subtype.val A.spectral_eq_conj_sortedDiag
  change eigenFrame A.sortedUnitary A.val = _
  rw [he,frame_undo]
  rfl

def regularAt (P : OddPosLeadPoly) (A : HermitianMat 𝕜 n) : Prop :=
  Function.Bijective (fderiv ℝ (realMatrixMap P) (asHerm A))

theorem regular_iff_slopes (P : OddPosLeadPoly) (A : HermitianMat 𝕜 n) :
    regularAt P A ↔ ∀ i j, spectralSlope P.p (A.sortedEig i) (A.sortedEig j) ≠ 0 := by
  let U := A.sortedUnitary
  let D := fderiv ℝ (realMatrixMap P) (asHerm A)
  have h := (real_differential P (asHerm A) U _ (spectral_frame A)).2
  constructor
  · intro hr
    let J : HermitianMat 𝕜 n :=
      ⟨fun _ _ => 1,Matrix.IsHermitian.ext fun _ _ => star_one _⟩
    obtain ⟨B,hB⟩ := hr.2 (asHerm (J.conj U))
    have hb (i j) : eigenFrame U (D B).val i j = 1 := by
      rw [show D B = _ from hB]
      change eigenFrame U (U.val * J.val * U.valᴴ) i j = 1
      rw [frame_undo]
    intro i j he
    have hh := h B i j
    rw [he,RCLike.ofReal_zero,zero_mul] at hh
    exact one_ne_zero ((hb i j).symm.trans hh)
  · intro hs
    have hi : Function.Injective D := by
      intro B C he
      apply Subtype.ext
      apply frame_injective U
      ext i j
      have hne : (spectralSlope P.p (A.sortedEig i) (A.sortedEig j):𝕜) ≠ 0 :=
        RCLike.ofReal_eq_zero.not.mpr (hs _ _)
      apply mul_left_cancel₀ hne
      rw [← h,← h]
      change eigenFrame U (D B).val i j = eigenFrame U (D C).val i j
      rw [he]
    exact ⟨hi,(LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp hi⟩

/-- The full real differential is nonsingular exactly when no scalar
derivative vanishes and no two distinct spectral values collide. -/
theorem regular_iff (P : OddPosLeadPoly) (A : HermitianMat 𝕜 n) :
    regularAt P A ↔
      (∀ i, P.p.derivative.eval (A.sortedEig i) ≠ 0) ∧
      ∀ i j, A.sortedEig i ≠ A.sortedEig j → P.p.eval (A.sortedEig i) ≠ P.p.eval (A.sortedEig j) := by
  rw [regular_iff_slopes]
  constructor
  · intro h
    refine ⟨fun i => by simpa only [spectralSlope,ite_true] using h i i,?_⟩
    intro i j he he'
    apply h i j
    rw [spectralSlope,ite_eq_right he,he',sub_self,zero_div]
  · rintro ⟨hd,hc⟩ i j
    unfold spectralSlope
    split
    · exact hd i
    next h =>
      exact div_ne_zero (sub_ne_zero.mpr (hc i j h)) (sub_ne_zero.mpr h)

theorem regular_implies_open (P : OddPosLeadPoly) (A : HermitianMat 𝕜 n) (h : regularAt P A) :
    A ∈ openLocus (matPoly P) := by
  obtain ⟨hd,hc⟩ := (regular_iff P A).mp h
  rw [openLocus_matPoly_eq]
  exact ⟨fun i hi => hd i (P.deriv_eq_zero_of_isLocalExtr hi),hc⟩

lemma simple_root_extremum (p : ℝ[X]) (x : ℝ) (hz : p.derivative.eval x = 0)
    (hs : p.derivative.derivative.eval x ≠ 0) : IsLocalExtr p.eval x := by
  have h : deriv p.eval = p.derivative.eval := funext fun _ => p.deriv
  have hd : deriv p.eval x = 0 := (congrFun h x).trans hz
  have he : deriv (deriv p.eval) x ≠ 0 := by rw [h,Polynomial.deriv]; exact hs
  rcases he.lt_or_gt with hl|hl
  · exact Or.inr (isLocalMax_of_deriv_deriv_neg hl hd p.continuous.continuousAt)
  · exact Or.inl (isLocalMin_of_deriv_deriv_pos hl hd p.continuous.continuousAt)

theorem simple_open_iff_regular (P : OddPosLeadPoly) (A : HermitianMat 𝕜 n)
    (hs : ∀ i, P.p.derivative.eval (A.sortedEig i) = 0 →
      P.p.derivative.derivative.eval (A.sortedEig i) ≠ 0) :
    A ∈ openLocus (matPoly P) ↔ regularAt P A := by
  refine ⟨?_,regular_implies_open P A⟩
  rw [openLocus_matPoly_eq,regular_iff]
  exact fun h => ⟨fun i hi => h.1 i (simple_root_extremum P.p _ hi (hs i hi)),h.2⟩

/-- A concrete stationary inflection at every positive matrix size. -/
theorem cube_open_singular (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (hn : 0 < n) :
    let P := OddPosLeadPoly.cubicPoly 0
    let A := HermitianMat.diag (𝕜 := 𝕜) (fun _ : Fin n => (0:ℝ))
    A ∈ openLocus (matPoly P) ∧ A ∈ robustLocus (matPoly P) ∧
      A ∈ stableCore (matPoly P) ∧ ¬ regularAt P A := by
  intro P A
  have h : A ∈ robustLocus (matPoly P) := by rw [CubicMenus.cube_robustLocus_eq_univ]; trivial
  refine ⟨robustLocus_subset_openLocus _ h,h,by rwa [stableCore_matPoly_eq_robustLocus],?_⟩
  intro hr
  apply ((regular_iff P A).mp hr).1 ⟨0,hn⟩
  have he : A.sortedEig = fun _ => 0 := HermitianMat.sortedEig_diag monotone_const
  rw [he]
  norm_num [P,OddPosLeadPoly.cubicPoly,derivative_pow]

end

end StructureCompetition.MatrixPolynomial
