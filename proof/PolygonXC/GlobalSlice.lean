module

public import PolygonXC.GlobalDefs
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# A bounded slice of a lifted affine span

The affine span has a finite presentation by equations. In addition to nonnegativity, impose
one upper bound on the sum of all coordinates. This preserves all the lifted points, gives
a bounded polyhedron, and costs just one extra inequality.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped EuclideanGeometry Matrix
open PolygonExtensionComplexity

namespace PolygonXC

variable {n r : ℕ}

/-- Take the identity minus a projection onto the direction subspace. Its value at a fixed
base point of the affine space determines the required system of equations. -/
private lemma affine_equations (S : AffineSubspace ℝ (Fin r → ℝ))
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

private lemma bounded_inequalities (M : ℝ) :
    ∃ (A : Matrix (Fin (r + 1)) (Fin r) ℝ) (b : Fin (r + 1) → ℝ),
      ∀ z, A *ᵥ z ≤ b ↔ (∀ k, 0 ≤ z k) ∧ ∑ k, z k ≤ M := by
  let A : Matrix (Fin (r + 1)) (Fin r) ℝ :=
    Matrix.of (Fin.cons (fun _ ↦ 1) (-(1 : Matrix (Fin r) (Fin r) ℝ)))
  let b : Fin (r + 1) → ℝ := Fin.cons M 0
  refine ⟨A, b, fun z ↦ ?_⟩
  have h₀ : (A *ᵥ z) 0 = ∑ k, z k := by
    change (∑ k, (1 : ℝ) * z k) = _
    simp
  have h₁ (k : Fin r) : (A *ᵥ z) k.succ = -z k := by
    change ((-(1 : Matrix (Fin r) (Fin r) ℝ)) *ᵥ z) k = -z k
    rw [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply]
  constructor
  · intro h
    constructor
    · intro k
      simpa only [h₁, b, Fin.cons_succ, Pi.zero_apply, neg_nonpos] using h k.succ
    · simpa only [h₀, b, Fin.cons_zero] using h 0
  · rintro ⟨hnn, hsum⟩ k
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · simpa only [h₀, b, Fin.cons_zero] using hsum
    · simpa only [h₁, b, Fin.cons_succ, Pi.zero_apply, neg_nonpos] using hnn i

private lemma bounded_slice_convex (S : AffineSubspace ℝ (Fin r → ℝ)) (M : ℝ) :
    Convex ℝ {z | ((∀ k, 0 ≤ z k) ∧ ∑ k, z k ≤ M) ∧ z ∈ S} := by
  rintro z ⟨⟨hz, hsz⟩, hzS⟩ w ⟨⟨hw, hsw⟩, hwS⟩ a b ha hb hab
  refine ⟨⟨fun k ↦ add_nonneg (mul_nonneg ha (hz k)) (mul_nonneg hb (hw k)), ?_⟩,
    S.convex hzS hwS ha hb hab⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_left hsz ha)
    (mul_le_mul_of_nonneg_left hsw hb)).trans (by rw [← add_mul, hab, one_mul])

/-- A lift whose nonnegative affine span projects inside the convex hull gives an extended
formulation, including the boundedness required by the original definition. -/
theorem formulation_of_lift (hn : 0 < n) (p : Fin n → ℝ²) (U : Fin n → Fin r → ℝ)
    (π : (Fin r → ℝ) →ₗ[ℝ] ℝ²) (hnn : ∀ i k, 0 ≤ U i k) (hp : ∀ i, π (U i) = p i)
    (hull : ∀ z ∈ affineSpan ℝ (Set.range U), (∀ k, 0 ≤ z k) →
      π z ∈ convexHull ℝ (Set.range p)) :
    HasExtendedFormulation (convexHull ℝ (Set.range p)) (r + 1) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let S := affineSpan ℝ (Set.range U)
  have hS (i : Fin n) : U i ∈ S := subset_affineSpan ℝ _ (Set.mem_range_self i)
  let M : ℝ := ∑ i, ∑ k, U i k
  have hsum (i : Fin n) : 0 ≤ ∑ k, U i k := Finset.sum_nonneg (fun k _ ↦ hnn i k)
  have hM : 0 ≤ M := Finset.sum_nonneg (fun i _ ↦ hsum i)
  obtain ⟨A, b, hA⟩ := bounded_inequalities (r := r) M
  obtain ⟨E, c, hE⟩ := affine_equations S (hS i₀)
  refine ⟨r, r, A, b, E, c, π, ?_⟩
  let Q : Set (Fin r → ℝ) := {z | A *ᵥ z ≤ b ∧ E *ᵥ z = c}
  have hQ : Q = {z | ((∀ k, 0 ≤ z k) ∧ ∑ k, z k ≤ M) ∧ z ∈ S} := by
    ext z
    exact and_congr (hA z) (hE z)
  have hrow (i : Fin n) : U i ∈ Q :=
    ⟨(hA _).mpr ⟨hnn i, Finset.single_le_sum (fun t _ ↦ hsum t) (Finset.mem_univ i)⟩,
      (hE _).mpr (hS i)⟩
  refine ⟨⟨_, hrow i₀⟩, ?_, Set.Subset.antisymm ?_ ?_⟩
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨M, fun z hz ↦ ?_⟩
    obtain ⟨hz₀, hzM⟩ := (hA z).mp hz.1
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hM]
    intro k
    rw [Real.norm_eq_abs, abs_of_nonneg (hz₀ k)]
    exact (Finset.single_le_sum (fun t _ ↦ hz₀ t) (Finset.mem_univ k)).trans hzM
  · rintro _ ⟨z, hz, rfl⟩
    exact hull z ((hE z).mp hz.2) ((hA z).mp hz.1).1
  · have hconv : Convex ℝ Q := hQ.symm ▸ bounded_slice_convex S M
    refine convexHull_min ?_ (hconv.linear_image π)
    rintro _ ⟨i, rfl⟩
    exact ⟨U i, hrow i, hp i⟩

end PolygonXC
