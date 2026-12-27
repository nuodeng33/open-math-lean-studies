/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import PolygonXC.GlobalDefs
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
The bounded linear formulation from `PolygonXC.GlobalDefs`, generalized to every
Euclidean dimension. The affine equations are as in `PolygonXC.GlobalSlice`.
Balanced rows make the slice bounded without an extra inequality.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace FixedXC

open scoped Matrix

abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d n r : ℕ}

/-- An exact, bounded linear extension with `m` inequalities and any finite
number of equality constraints. -/
def HasExtendedFormulation (P : Set (Point d)) (m : ℕ) : Prop :=
  ∃ (l k : ℕ) (A : Matrix (Fin m) (Fin l) ℝ) (b : Fin m → ℝ)
    (E : Matrix (Fin k) (Fin l) ℝ) (c : Fin k → ℝ)
    (π : (Fin l → ℝ) →ₗ[ℝ] Point d),
    let Q : Set (Fin l → ℝ) := {z | A *ᵥ z ≤ b ∧ E *ᵥ z = c}
    Q.Nonempty ∧ Bornology.IsBounded Q ∧ π '' Q = P

/-- Minimum number of inequalities in such a formulation. -/
def extensionComplexity (P : Set (Point d)) : ℕ :=
  sInf {m : ℕ | HasExtendedFormulation P m}

theorem extensionComplexity_le {P : Set (Point d)} {m : ℕ}
    (h : HasExtendedFormulation P m) : extensionComplexity P ≤ m :=
  Nat.sInf_le h

/-- In dimension two the formulation agrees by definition with the planar target. -/
theorem planar_formulation (P : Set (Point 2)) (m : ℕ) :
    HasExtendedFormulation P m ↔ PolygonExtensionComplexity.HasExtendedFormulation P m :=
  Iff.rfl

theorem planar_complexity (P : Set (Point 2)) :
    extensionComplexity P = PolygonExtensionComplexity.extensionComplexity P := rfl

/-- An affine subspace in finite coordinates is cut out by finitely many equations. -/
lemma affine_equations (S : AffineSubspace ℝ (Fin r → ℝ))
    {u : Fin r → ℝ} (hu : u ∈ S) :
    ∃ (E : Matrix (Fin r) (Fin r) ℝ) (c : Fin r → ℝ),
      ∀ z, E *ᵥ z = c ↔ z ∈ S := by
  let D := S.direction
  let F : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    LinearMap.id - D.subtype.comp D.subtype.leftInverse
  have hker : ∀ z, F z = 0 ↔ z ∈ D := by
    intro z
    change z - D.subtype (D.subtype.leftInverse z) = 0 ↔ z ∈ D
    rw [sub_eq_zero]
    constructor
    · intro hz
      rw [hz]
      exact (D.subtype.leftInverse z).property
    · intro hz
      exact congrArg D.subtype
        (LinearMap.leftInverse_apply_of_inj D.ker_subtype ⟨z, hz⟩).symm
  refine ⟨F.toMatrix', F u, fun z ↦ ?_⟩
  rw [LinearMap.toMatrix'_mulVec, ← sub_eq_zero, ← map_sub, hker]
  exact AffineSubspace.vsub_right_mem_direction_iff_mem hu z

/-- Every point of the affine span has the same coordinate sum as the generators. -/
private theorem sum_in_span {U : Fin n → Fin r → ℝ} {R : ℝ}
    (hs : ∀ i, ∑ k, U i k = R) (z : Fin r → ℝ) (hz : z ∈ affineSpan ℝ (Set.range U)) :
    ∑ k, z k = R := by
  let F := ∑ k : Fin r, (LinearMap.proj k : (Fin r → ℝ) →ₗ[ℝ] ℝ)
  have hf : Set.EqOn F.toAffineMap (AffineMap.const ℝ _ R) (Set.range U) := by
    rintro _ ⟨i, rfl⟩
    change F (U i) = R
    simpa [F] using hs i
  have he : F z = R := AffineMap.eqOn_affineSpan hf hz
  simpa [F] using he

/-- Nonnegativity of the lifted coordinates gives exactly `r` inequalities. -/
theorem formulation_of_balanced_lift (hn : 0 < n) (p : Fin n → Point d)
    (U : Fin n → Fin r → ℝ) (π : (Fin r → ℝ) →ₗ[ℝ] Point d)
    (hnn : ∀ i k, 0 ≤ U i k) {R : ℝ} (hs : ∀ i, ∑ k, U i k = R)
    (hp : ∀ i, π (U i) = p i)
    (hull : ∀ z ∈ affineSpan ℝ (Set.range U), (∀ k, 0 ≤ z k) →
      π z ∈ convexHull ℝ (Set.range p)) :
    HasExtendedFormulation (convexHull ℝ (Set.range p)) r := by
  let i₀ : Fin n := ⟨0, hn⟩
  let S := affineSpan ℝ (Set.range U)
  have hS (i : Fin n) : U i ∈ S := subset_affineSpan ℝ _ (Set.mem_range_self i)
  have hR : 0 ≤ R := (hs i₀) ▸ Finset.sum_nonneg (s := Finset.univ) (fun k _ ↦ hnn i₀ k)
  obtain ⟨E, c, hE⟩ := affine_equations S (hS i₀)
  let A := -(1 : Matrix (Fin r) (Fin r) ℝ)
  let Q : Set (Fin r → ℝ) := {z | A *ᵥ z ≤ 0 ∧ E *ᵥ z = c}
  have hQ (z : Fin r → ℝ) : z ∈ Q ↔ 0 ≤ z ∧ z ∈ S := by
    simp [Q, A, Matrix.neg_mulVec, hE]
  have hrow (i : Fin n) : U i ∈ Q := (hQ _).mpr ⟨hnn i, hS i⟩
  refine ⟨r, r, A, 0, E, c, π, ⟨_, hrow i₀⟩, ?_, Set.Subset.antisymm ?_ ?_⟩
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨R, fun z hz ↦ ?_⟩
    obtain ⟨hz₀, hzS⟩ := (hQ z).mp hz
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
    intro k
    rw [Real.norm_eq_abs, abs_of_nonneg (hz₀ k), ← sum_in_span hs z hzS]
    exact Finset.single_le_sum (fun t _ ↦ hz₀ t) (Finset.mem_univ k)
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hz₀, hzS⟩ := (hQ z).mp hz
    exact hull z hzS hz₀
  · have hconv : Convex ℝ Q := by
      intro z hz w hw a b ha hb hab
      obtain ⟨hz₀, hzS⟩ := (hQ z).mp hz
      obtain ⟨hw₀, hwS⟩ := (hQ w).mp hw
      exact (hQ _).mpr ⟨fun k ↦ add_nonneg (mul_nonneg ha (hz₀ k)) (mul_nonneg hb (hw₀ k)),
        S.convex hzS hwS ha hb hab⟩
    refine convexHull_min ?_ (hconv.linear_image π)
    rintro _ ⟨i, rfl⟩
    exact ⟨U i, hrow i, hp i⟩

end FixedXC
