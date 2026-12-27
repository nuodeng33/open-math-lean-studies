module

public import PolygonXC.GlobalColumns
public import PolygonXC.GlobalSlice
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Tactic.FinCases

/-!
# From affine tests to a linear projection

A nonnegative factor common to all valid affine tests supplies a linear projection of its
rows onto the input points. Every test lifts to a nonnegative linear form on the orthant.
Agreement of affine maps extends from the lifted rows to their affine span, so separation
implies that the projected nonnegative slice lies in the required convex hull.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped EuclideanGeometry Matrix
open PolygonExtensionComplexity

namespace PolygonXC

variable {n r : ℕ} {U : Fin n → Fin r → ℝ} {p : Fin n → ℝ²}

private lemma linear_witness {v : Fin n → ℝ} (h : Represented U v) :
    ∃ F : (Fin r → ℝ) →ₗ[ℝ] ℝ, (∀ z, (∀ k, 0 ≤ z k) → 0 ≤ F z) ∧
      ∀ i, F (U i) = v i := by
  obtain ⟨w, hw, heq⟩ := h
  let F : (Fin r → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ z ⬝ᵥ w
      map_add' := fun _ _ ↦ add_dotProduct _ _ _
      map_smul' := fun a z ↦ smul_dotProduct a z w }
  refine ⟨F, ?_, fun i ↦ (heq i).symm⟩
  intro z hz
  change 0 ≤ ∑ k, z k * w k
  exact Finset.sum_nonneg (fun k _ ↦ mul_nonneg (hz k) (hw k))

private lemma planar_expansion (q : ℝ²) :
    q 0 • EuclideanSpace.single 0 (1 : ℝ) + q 1 • EuclideanSpace.single 1 (1 : ℝ) = q := by
  ext i
  fin_cases i <;> simp [EuclideanSpace.single]

/-- Every affine test nonnegative on the input has a nonnegative representation. -/
private def AllTests (p : Fin n → ℝ²) (U : Fin n → Fin r → ℝ) : Prop :=
  ∀ (f : ℝ² →ₗ[ℝ] ℝ) (c : ℝ), (∀ i, 0 ≤ f (p i) + c) →
    Represented U (fun i ↦ f (p i) + c)

private lemma tests_of_coordinates
    (h : ∀ a b c : ℝ, (∀ i, 0 ≤ a * p i 0 + b * p i 1 + c) →
      Represented U (fun i ↦ a * p i 0 + b * p i 1 + c)) :
    AllTests p U := by
  intro f c hf
  let a := f (EuclideanSpace.single 0 1)
  let b := f (EuclideanSpace.single 1 1)
  have hcoord (q : ℝ²) : f q = a * q 0 + b * q 1 := by
    calc
      _ = f (q 0 • EuclideanSpace.single 0 1 + q 1 • EuclideanSpace.single 1 1) :=
        congrArg f (planar_expansion q).symm
      _ = _ := by simp only [map_add, map_smul, smul_eq_mul, a, b, mul_comm]
  simp only [hcoord] at hf ⊢
  exact h a b c hf

private lemma project_coordinate (ht : AllTests p U) (f : ℝ² →ₗ[ℝ] ℝ) :
    ∃ X : (Fin r → ℝ) →ₗ[ℝ] ℝ, ∀ i, X (U i) = f (p i) := by
  let M := ∑ i, |f (p i)|
  have hM : 0 ≤ M := Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
  have hpos (i : Fin n) : 0 ≤ f (p i) + M := by
    have hle : |f (p i)| ≤ M :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (f (p j))) (Finset.mem_univ i)
    rw [add_comm]
    exact neg_le_iff_add_nonneg.mp ((neg_le_abs _).trans hle)
  obtain ⟨X, _, hX⟩ := linear_witness (ht f M hpos)
  obtain ⟨Y, _, hY⟩ := linear_witness (ht 0 M (fun _ ↦ by simpa using hM))
  refine ⟨X - Y, fun i ↦ ?_⟩
  simp [hX, hY]

private lemma project_rows (ht : AllTests p U) :
    ∃ π : (Fin r → ℝ) →ₗ[ℝ] ℝ², ∀ i, π (U i) = p i := by
  obtain ⟨X, hX⟩ := project_coordinate ht (EuclideanSpace.projₗ 0)
  obtain ⟨Y, hY⟩ := project_coordinate ht (EuclideanSpace.projₗ 1)
  refine ⟨X.smulRight (EuclideanSpace.single 0 1) + Y.smulRight (EuclideanSpace.single 1 1),
    fun i ↦ ?_⟩
  rw [LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.smulRight_apply, hX, hY]
  exact planar_expansion (p i)

private lemma projected_mem_convexHull (ht : AllTests p U) (π : (Fin r → ℝ) →ₗ[ℝ] ℝ²)
    (hp : ∀ i, π (U i) = p i) (z : Fin r → ℝ) (hz : z ∈ affineSpan ℝ (Set.range U))
    (hnn : ∀ k, 0 ≤ z k) : π z ∈ convexHull ℝ (Set.range p) := by
  by_contra hbad
  obtain ⟨f, u, hlt, hgt⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    ((Set.finite_range p).isCompact_convexHull ℝ).isClosed hbad
  have hgood (i : Fin n) : 0 ≤ f.toLinearMap (p i) + -u := by
    rw [← sub_eq_add_neg]
    exact sub_nonneg.mpr (hgt _ (subset_convexHull ℝ _ (Set.mem_range_self i))).le
  obtain ⟨W, hW, heq⟩ := linear_witness (ht f.toLinearMap (-u) hgood)
  let A : (Fin r → ℝ) →ᵃ[ℝ] ℝ :=
    (f.toLinearMap.comp π).toAffineMap + AffineMap.const ℝ _ (-u)
  have hagree : Set.EqOn A W.toAffineMap (Set.range U) := by
    rintro _ ⟨i, rfl⟩
    change f.toLinearMap (π (U i)) + -u = W (U i)
    rw [hp, heq]
  have hz' : f (π z) + -u = W z := AffineMap.eqOn_affineSpan hagree hz
  exact hlt.not_ge (sub_nonneg.mp (by rw [sub_eq_add_neg, hz']; exact hW z hnn))

/-- A common nonnegative representation of all valid affine inequalities gives a bounded
extended formulation with a single additional inequality. -/
theorem formulation_of_affineWidth (hn : 0 < n) (p : Fin n → ℝ²) (U : Fin n → Fin r → ℝ)
    (hnn : ∀ i k, 0 ≤ U i k)
    (h : ∀ a b c : ℝ, (∀ i, 0 ≤ a * p i 0 + b * p i 1 + c) →
      Represented U (fun i ↦ a * p i 0 + b * p i 1 + c)) :
    HasExtendedFormulation (convexHull ℝ (Set.range p)) (r + 1) := by
  have ht := tests_of_coordinates h
  obtain ⟨π, hp⟩ := project_rows ht
  exact formulation_of_lift hn p U π hnn hp (projected_mem_convexHull ht π hp)

end PolygonXC
