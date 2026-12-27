module

public import FixedXC.VertexField
public import PolygonXC.LowerDense
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.Topology.Instances.Matrix

/-! A full-dimensional set of generic vertices in every dimension at least two.
A perturbation of the moment curve retains strict supporting tests and a
nonsingular affine frame. -/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace FixedXC.Lower

open scoped Matrix
variable {d n : ℕ}

private lemma extreme_of_strict_min (p : Fin n → Point d) (i : Fin n)
    (f : Point d →ₗ[ℝ] ℝ) (hs : ∀ j, i ≠ j → f (p i) < f (p j)) :
    p i ∈ (convexHull ℝ (Set.range p)).extremePoints ℝ := by
  let H : Set (Point d) := {x | x = p i ∨ f (p i) < f x}
  have hc : Convex ℝ H := by
    refine convex_iff_forall_pos.mpr ?_
    intro x hx y hy a b ha hb hab
    have h : a * f (p i) + b * f (p i) = f (p i) := by rw [← add_mul, hab, one_mul]
    have he : f (a • x + b • y) = a * f x + b * f y := by simp
    rcases hx with rfl | hx
    · rcases hy with rfl | hy
      · exact .inl (by rw [← add_smul, hab, one_smul])
      · exact .inr (by rw [he]; linarith only [h, mul_lt_mul_of_pos_left hy hb])
    · have hy' : f (p i) ≤ f y := hy.elim (fun e ↦ e.symm ▸ le_rfl) le_of_lt
      exact .inr (by rw [he]; linarith only [h, mul_lt_mul_of_pos_left hx ha,
        mul_le_mul_of_nonneg_left hy' hb.le])
  have hsub : convexHull ℝ (Set.range p) ⊆ H := by
    refine convexHull_min ?_ hc
    rintro _ ⟨j, rfl⟩
    rcases eq_or_ne i j with h | h
    · exact .inl (congrArg p h.symm)
    · exact .inr (hs j h)
  rw [(convex_convexHull ℝ _).mem_extremePoints_iff_forall_add_sub]
  refine ⟨subset_convexHull ℝ _ (Set.mem_range_self i), fun v hp hm ↦ ?_⟩
  rcases hsub hp with h | h
  · simpa using h
  rcases hsub hm with h' | h'
  · simpa using h'
  rw [map_add] at h
  rw [map_sub] at h'
  linarith

private def frame (e : Fin (d+1) → Fin n) (w : Fin n × Fin d → ℝ) :
    Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
  Matrix.of fun i ↦ Fin.cons 1 (fun j ↦ w (e i, j))

private theorem frame_continuous (e : Fin (d+1) → Fin n) : Continuous (frame e) := by
  apply continuous_matrix
  intro i j
  cases j using Fin.cases with
  | zero => exact continuous_const
  | succ j =>
    simp only [frame, Matrix.of_apply, Fin.cons_succ]
    exact continuous_apply _

private theorem frame_full (e : Fin (d+1) → Fin n) (p : Fin n → Point d)
    (h : (frame e (fun a ↦ p a.1 a.2)).det ≠ 0) :
    affineSpan ℝ (convexHull ℝ (Set.range p)) = ⊤ := by
  let A := frame e (fun a ↦ p a.1 a.2)
  have hi : IsUnit A := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  rw [affineSpan_convexHull]
  apply top_unique
  intro x _
  obtain ⟨c, hc⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr hi
    (Fin.cons 1 (fun j ↦ x j))
  have hs : ∑ i, c i = 1 := by
    simpa only [Matrix.vecMul, dotProduct, Matrix.col_apply, A, frame, Matrix.of_apply,
      Fin.cons_zero, mul_one] using congrFun hc 0
  have hx : ∑ i, c i • (p ∘ e) i = x := by
    ext j
    change EuclideanSpace.projₗ j _ = x j
    rw [map_sum]
    have hj (i : Fin n) : EuclideanSpace.projₗ j (p i) = p i j := rfl
    simpa only [map_smul, smul_eq_mul, hj, Matrix.vecMul, dotProduct, Matrix.col_apply, A,
      frame, Matrix.of_apply, Fin.cons_succ, Function.comp_apply] using congrFun hc j.succ
  have ht := affineCombination_mem_affineSpan hs (p ∘ e)
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hs, hx] at ht
  exact affineSpan_mono ℝ (Set.range_comp_subset_range e p) ht

private def good (e : Fin (d+3) → Fin n) : Set (Fin n × Fin (d+2) → ℝ) :=
  {w | (frame e w).det ≠ 0} ∩
  {w | ∀ i j : Fin n, i ≠ j → w (i, 1) - 2 * i.val * w (i, 0) <
    w (j, 1) - 2 * i.val * w (j, 0)}

private theorem good_open (e : Fin (d+3) → Fin n) : IsOpen (good e) := by
  refine IsOpen.inter (isOpen_ne_fun (frame_continuous e).matrix_det continuous_const) ?_
  simp only [Set.ofPred_forall]
  refine isOpen_iInter_of_finite (fun i ↦ isOpen_iInter_of_finite (fun j ↦ ?_))
  refine isOpen_iInter_of_finite (fun _ ↦ ?_)
  exact isOpen_lt (by fun_prop) (by fun_prop)

private theorem good_nonempty (e : Fin (d+3) ↪ Fin n) : (good e).Nonempty := by
  let w : Fin n × Fin (d+2) → ℝ := fun a ↦ (a.1.val : ℝ) ^ (a.2.val + 1)
  refine ⟨w, ?_, fun i j hij ↦ ?_⟩
  · let v := fun i ↦ ((e i).val : ℝ)
    have hev : frame e w = Matrix.vandermonde v := by
      ext i j
      cases j using Fin.cases <;> simp [frame, w, v, Matrix.vandermonde_apply]
    change (frame e w).det ≠ 0
    rw [hev, Matrix.det_vandermonde_ne_zero_iff]
    exact fun i j h ↦ e.injective (Fin.ext (Nat.cast_injective h))
  · have h : (i.val : ℝ) ≠ (j.val : ℝ) := by
      exact_mod_cast (show i.val ≠ j.val from fun he ↦ hij (Fin.ext he))
    simp only [w, Fin.val_one, Fin.val_zero, zero_add, pow_one, one_add_one_eq_two]
    linarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr h)]

/-- The first `d+1` entries span the ambient affine space. All coordinates are
algebraically independent, and each row is a distinct extreme point. -/
theorem generic_vertices (hd : 2 ≤ d) (hn : d+1 ≤ n) :
    ∃ p : Fin n → Point d, Function.Injective p ∧
      affineSpan ℝ (convexHull ℝ (Set.range p)) = ⊤ ∧
      (convexHull ℝ (Set.range p)).extremePoints ℝ = Set.range p ∧
      AlgebraicIndependent ℚ (fun a : Fin n × Fin d ↦ p a.1 a.2) ∧
      ∀ i, ∃ f : Point d →ₗ[ℝ] ℝ, ∀ j, i ≠ j → f (p i) < f (p j) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
  let e : Fin (d+3) ↪ Fin n := Fin.castLEEmb hn
  obtain ⟨w, ⟨hf, hw⟩, hi⟩ :=
    PolygonXC.Lower.independent_in_open (good_open e) (good_nonempty e)
  let p : Fin n → Point (d+2) := fun i ↦ WithLp.toLp 2 (fun j ↦ w (i,j))
  refine ⟨p, ?_, frame_full e p hf, Set.Subset.antisymm extremePoints_convexHull_subset ?_, hi, ?_⟩
  · intro i j hij
    have h : w (i,0) = w (j,0) := congrArg (fun x : Point (d+2) ↦ x 0) hij
    exact (Prod.ext_iff.mp (hi.injective h)).1
  · rintro _ ⟨i, rfl⟩
    exact extreme_of_strict_min p i
      (EuclideanSpace.projₗ 1 - (2 * (i.val : ℝ)) • EuclideanSpace.projₗ 0) (hw i)

  · exact fun i ↦ ⟨EuclideanSpace.projₗ 1 - (2 * (i.val : ℝ)) • EuclideanSpace.projₗ 0, hw i⟩

end FixedXC.Lower
