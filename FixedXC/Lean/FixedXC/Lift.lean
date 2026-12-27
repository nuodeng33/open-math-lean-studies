module

public import FixedXC.Balance
public import FixedXC.Slice
public import FixedXC.Economy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-! All nonnegative affine tests in arbitrary Euclidean dimension. -/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace FixedXC

open PolygonXC
open scoped Matrix
variable {d n r : ℕ} {U : Fin n → Fin r → ℝ} {p : Fin n → Point d}

/-- Linear part and constant term of a valid affine inequality. -/
abbrev Test (p : Fin n → Point d) :=
  {a : (Point d →ₗ[ℝ] ℝ) × ℝ // ∀ i, 0 ≤ a.1 (p i) + a.2}

def testColumn (p : Fin n → Point d) (i : Fin n) (j : Test p) : ℝ :=
  j.val.1 (p i) + j.val.2

private theorem test_complement (j : Test p) :
    ∃ j' R, ∀ i, testColumn p i j + testColumn p i j' = R := by
  let R := ∑ i, testColumn p i j
  have hu (i) : testColumn p i j ≤ R :=
    Finset.single_le_sum (fun l _ ↦ j.property l) (Finset.mem_univ i)
  have hh (i) : 0 ≤ (-j.val.1) (p i) + (R - j.val.2) := by
    have hi := hu i
    unfold testColumn at hi
    rw [LinearMap.neg_apply]
    linarith
  refine ⟨⟨(-j.val.1, R - j.val.2), hh⟩, R, fun i ↦ ?_⟩
  simp only [testColumn, LinearMap.neg_apply]
  ring

/-- All tests have signed coordinates in dimension `d+1`. -/
theorem test_coordinates (p : Fin n → Point d) :
    ∃ P : Fin n → Fin (d+1) → ℝ, ∀ j : Test p, ∃ c : Fin (d+1) → ℝ,
      ∀ i, testColumn p i j = ∑ a, P i a * c a := by
  let B := EuclideanSpace.basisFun (Fin d) ℝ
  refine ⟨fun i ↦ Fin.cons 1 (fun k ↦ p i k), fun j ↦
    ⟨Fin.cons j.val.2 (fun k ↦ j.val.1 (B k)), fun i ↦ ?_⟩⟩
  have he : j.val.1 (p i) = ∑ k, p i k * j.val.1 (B k) := by
    have h := congrArg j.val.1 (B.sum_repr (p i)).symm
    simpa only [map_sum, map_smul, smul_eq_mul, B, EuclideanSpace.basisFun_repr] using h
  rw [Fin.sum_univ_succ]
  simp only [testColumn, he, Fin.cons_zero, Fin.cons_succ, one_mul, add_comm]

/-- Every nonnegative test on the original data is linear and nonnegative on
the lifted coordinate orthant. -/
private def Lifts (p : Fin n → Point d) (U : Fin n → Fin r → ℝ) : Prop :=
  ∀ (f : Point d →ₗ[ℝ] ℝ) (c : ℝ), (∀ i, 0 ≤ f (p i) + c) →
    ∃ F : (Fin r → ℝ) →ₗ[ℝ] ℝ, (∀ z, (∀ k, 0 ≤ z k) → 0 ≤ F z) ∧
      ∀ i, F (U i) = f (p i) + c

private theorem lifts_of_representation
    (h : ∀ j : Test p, ∃ c : Fin r → ℝ, (∀ k, 0 ≤ c k) ∧
      ∀ i, testColumn p i j = ∑ k, U i k * c k) : Lifts p U := by
  intro f c hf
  obtain ⟨w, hw, heq⟩ := h ⟨(f,c), hf⟩
  let F : (Fin r → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ z ⬝ᵥ w
      map_add' := fun _ _ ↦ add_dotProduct _ _ _
      map_smul' := fun a z ↦ smul_dotProduct a z w }
  refine ⟨F, ?_, fun i ↦ (heq i).symm⟩
  intro z hz
  change 0 ≤ ∑ k, z k * w k
  exact Finset.sum_nonneg (fun k _ ↦ mul_nonneg (hz k) (hw k))

private theorem project_coordinate (ht : Lifts p U) (f : Point d →ₗ[ℝ] ℝ) :
    ∃ X : (Fin r → ℝ) →ₗ[ℝ] ℝ, ∀ i, X (U i) = f (p i) := by
  let M := ∑ i, |f (p i)|
  have hM : 0 ≤ M := Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
  have hpos (i : Fin n) : 0 ≤ f (p i) + M := by
    have hle : |f (p i)| ≤ M :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (f (p j))) (Finset.mem_univ i)
    rw [add_comm]
    exact neg_le_iff_add_nonneg.mp ((neg_le_abs _).trans hle)
  obtain ⟨X, _, hX⟩ := ht f M hpos
  obtain ⟨Y, _, hY⟩ := ht 0 M (fun _ ↦ by simpa using hM)
  refine ⟨X - Y, fun i ↦ ?_⟩
  simp [hX, hY]

private theorem project_rows (ht : Lifts p U) :
    ∃ π : (Fin r → ℝ) →ₗ[ℝ] Point d, ∀ i, π (U i) = p i := by
  choose X hX using fun k : Fin d ↦ project_coordinate ht (EuclideanSpace.projₗ k)
  let B := EuclideanSpace.basisFun (Fin d) ℝ
  refine ⟨∑ k, (X k).smulRight (B k), fun i ↦ ?_⟩
  simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, hX]
  exact B.sum_repr (p i)

private theorem projected_mem_convexHull (ht : Lifts p U)
    (π : (Fin r → ℝ) →ₗ[ℝ] Point d) (hp : ∀ i, π (U i) = p i)
    (z : Fin r → ℝ) (hz : z ∈ affineSpan ℝ (Set.range U))
    (hnn : ∀ k, 0 ≤ z k) : π z ∈ convexHull ℝ (Set.range p) := by
  by_contra hbad
  obtain ⟨f, u, hlt, hgt⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    ((Set.finite_range p).isCompact_convexHull ℝ).isClosed hbad
  have hgood (i : Fin n) : 0 ≤ f.toLinearMap (p i) + -u := by
    rw [← sub_eq_add_neg]
    exact sub_nonneg.mpr (hgt _ (subset_convexHull ℝ _ (Set.mem_range_self i))).le
  obtain ⟨W, hW, heq⟩ := ht f.toLinearMap (-u) hgood
  let A : (Fin r → ℝ) →ᵃ[ℝ] ℝ :=
    (f.toLinearMap.comp π).toAffineMap + AffineMap.const ℝ _ (-u)
  have hagree : Set.EqOn A W.toAffineMap (Set.range U) := by
    rintro _ ⟨i, rfl⟩
    change f.toLinearMap (π (U i)) + -u = W (U i)
    rw [hp, heq]
  have hz' : f (π z) + -u = W z := AffineMap.eqOn_affineSpan hagree hz
  exact hlt.not_ge (sub_nonneg.mp (by rw [sub_eq_add_neg, hz']; exact hW z hnn))

/-- A common width-`r` nonnegative representation of all valid affine tests yields
a bounded exact linear extension with exactly `r` inequalities. -/
theorem formulation_of_test_width (hn : 0 < n) (p : Fin n → Point d)
    (h : Width (testColumn p) r) :
    HasExtendedFormulation (convexHull ℝ (Set.range p)) r := by
  obtain ⟨U, R, hu, hs, hv⟩ := balance_width h test_complement
  have ht := lifts_of_representation hv
  obtain ⟨π, hp⟩ := project_rows ht
  exact formulation_of_balanced_lift hn p U π hu hs hp (projected_mem_convexHull ht π hp)

/-- Uniform sublinear size in fixed dimension for arbitrary lists of points. -/
theorem Economy.extensions (h : Economy (d+1)) (s : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : Fin n → Point d,
      ∃ m : ℕ, s * m ≤ n ∧ HasExtendedFormulation (convexHull ℝ (Set.range p)) m := by
  obtain ⟨N, hN⟩ := h s
  refine ⟨N+1, fun n hn p ↦ ?_⟩
  obtain ⟨P, hP⟩ := test_coordinates p
  obtain ⟨m, hm, hw⟩ := hN n (by omega) (Test p) P (testColumn p)
    (fun i j ↦ j.property i) hP
  exact ⟨m, hm, formulation_of_test_width (by omega) p hw⟩

theorem Economy.extensionComplexity_bound (h : Economy (d+1)) (s : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : Fin n → Point d,
      s * extensionComplexity (convexHull ℝ (Set.range p)) ≤ n := by
  obtain ⟨N, hN⟩ := h.extensions s
  refine ⟨N, fun n hn p ↦ ?_⟩
  obtain ⟨m, hm, hP⟩ := hN n hn p
  exact (Nat.mul_le_mul_left s (extensionComplexity_le hP)).trans hm

end FixedXC
