module

public import PolygonXC.LowerEF
public import PolygonXC.LowerDense

/-!
# Generic planar vertices

Near the integer samples of the parabola, each original tangent still has a unique
minimizer among the perturbed points. This open condition permits all `2n` coordinates
to be algebraically independent while keeping every point extreme on a strict chain.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped EuclideanGeometry
open PolygonExtensionComplexity

namespace PolygonXC

variable {n m : ℕ}

/-- Counting both coordinates improves the bound for generic planar points. -/
theorem generic_ef_lower (p : Fin n → ℝ²)
    (hi : AlgebraicIndependent ℚ (fun a : Fin n × Fin 2 ↦ p a.1 a.2))
    (hv : ∀ i, p i ∈ (convexHull ℝ (Set.range p)).extremePoints ℝ)
    (hf : HasExtendedFormulation (convexHull ℝ (Set.range p)) m) :
    8 * n ≤ (m + 3) ^ 2 := by
  let e := (Fintype.equivFin (Fin n × Fin 2)).symm
  have h := vertex_ef_lower (convex_convexHull ℝ _) hf _ (hi.comp e e.injective)
    (fun i ↦ ⟨_, hv (e i).1, (e i).2, rfl⟩)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  omega

theorem generic_xc_lower (p : Fin n → ℝ²)
    (hi : AlgebraicIndependent ℚ (fun a : Fin n × Fin 2 ↦ p a.1 a.2))
    (hv : ∀ i, p i ∈ (convexHull ℝ (Set.range p)).extremePoints ℝ) :
    8 * n ≤ (extensionComplexity (convexHull ℝ (Set.range p)) + 3) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h]
  · exact generic_ef_lower p hi hv (hull_minimal_formulation h p)

namespace Lower

private lemma extreme_of_strict_min (p : Fin n → ℝ²) (i : Fin n) (f : ℝ² →ₗ[ℝ] ℝ)
    (hs : ∀ j, i ≠ j → f (p i) < f (p j)) :
    p i ∈ (convexHull ℝ (Set.range p)).extremePoints ℝ := by
  let H : Set ℝ² := {x | x = p i ∨ f (p i) < f x}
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

private def good (n : ℕ) : Set (Fin n × Fin 2 → ℝ) :=
  {w | ∀ i j : Fin n, (i < j → w (i, 0) < w (j, 0)) ∧
    (i ≠ j → w (i, 1) - 2 * i.val * w (i, 0) < w (j, 1) - 2 * i.val * w (j, 0))}

private lemma good_open (n : ℕ) : IsOpen (good n) := by
  simp only [good, Set.ofPred_forall]
  refine isOpen_iInter_of_finite (fun i ↦ isOpen_iInter_of_finite (fun j ↦ ?_))
  rw [Set.ofPred_and]
  apply IsOpen.inter
  · by_cases h : i < j
    · simp only [h, true_implies]
      exact isOpen_lt (by fun_prop) (by fun_prop)
    · simp [h]
  · by_cases h : i = j
    · simp [h]
    · simp only [ne_eq, h, not_false_eq_true, true_implies]
      exact isOpen_lt (by fun_prop) (by fun_prop)

private lemma good_nonempty (n : ℕ) : (good n).Nonempty := by
  let w : Fin n × Fin 2 → ℝ := fun a ↦ if a.2 = 0 then (a.1.val : ℝ) else (a.1.val : ℝ) ^ 2
  refine ⟨w, fun i j ↦ ?_⟩
  simp only [w, one_ne_zero, ite_false, ite_true]
  constructor
  · intro hij
    exact_mod_cast (show i.val < j.val from hij)
  · intro hij
    have h : (i.val : ℝ) ≠ (j.val : ℝ) := by
      exact_mod_cast (show i.val ≠ j.val from fun e ↦ hij (Fin.ext e))
    linarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr h)]

end Lower

/-- Every size admits a strictly ordered planar chain, all of whose coordinates are
jointly algebraically independent and all of whose sampled points are extreme. -/
theorem generic_chain_exists (n : ℕ) :
    ∃ p : Fin n → ℝ², Chain (fun i ↦ p i 0) (fun i ↦ p i 1) ∧
      AlgebraicIndependent ℚ (fun a : Fin n × Fin 2 ↦ p a.1 a.2) ∧
      ∀ i, p i ∈ (convexHull ℝ (Set.range p)).extremePoints ℝ := by
  obtain ⟨w, hw, hi⟩ := Lower.independent_in_open (Lower.good_open n) (Lower.good_nonempty n)
  let p : Fin n → ℝ² := fun i ↦ WithLp.toLp 2 (fun j ↦ w (i, j))
  have hx : StrictMono (fun i ↦ p i 0) := fun i j hij ↦ (hw i j).1 hij
  have hs (i j : Fin n) (hne : i ≠ j) :
      p i 1 - 2 * i.val * p i 0 < p j 1 - 2 * i.val * p j 0 := (hw i j).2 hne
  refine ⟨p, ⟨hx, ?_⟩, hi, fun i ↦ ?_⟩
  · intro i j k hij hjk
    have h₁ := mul_lt_mul_of_pos_right (hs j i hij.ne') (sub_pos.mpr (hx hjk))
    have h₂ := mul_lt_mul_of_pos_right (hs j k hjk.ne) (sub_pos.mpr (hx hij))
    linarith only [h₁, h₂]
  · exact Lower.extreme_of_strict_min p i
      (EuclideanSpace.projₗ 1 - (2 * (i.val : ℝ)) • EuclideanSpace.projₗ 0) (hs i)

end PolygonXC
