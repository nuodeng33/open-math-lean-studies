module

public import PolygonXC.LowerField
public import PolygonXC.LowerVertices
import PolygonXC.GlobalLift
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.FinCases

/-!
# A lower bound on the size of actual linear extensions

The vertex field bound counts any collection of algebraically independent coordinates
of extreme points. Applying it to the abscissas of points on a parabola gives the
square-root lower bound for the bounded formulation in the original problem.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped EuclideanGeometry
open PolygonExtensionComplexity

namespace PolygonXC

variable {n m : ℕ}

/-- Every independent list of vertex coordinates provides a lower bound. -/
theorem vertex_ef_lower {P : Set ℝ²} (hc : Convex ℝ P) (hf : HasExtendedFormulation P m)
    (t : Fin n → ℝ) (hi : AlgebraicIndependent ℚ t)
    (ht : ∀ i, ∃ x ∈ P.extremePoints ℝ, ∃ j, x j = t i) :
    4 * n ≤ (m + 3) ^ 2 := by
  obtain ⟨k, g, hk, hmem⟩ := Lower.vertex_field hc hf
  let K := IntermediateField.adjoin ℚ (Set.range g)
  have ha (i : Fin n) : IsAlgebraic K (t i) := by
    obtain ⟨x, hx, j, he⟩ := ht i
    rw [← he]
    exact isAlgebraic_algebraMap (A := ℝ) (⟨x j, hmem x hx j⟩ : K)
  have hnk : n ≤ k := by simpa using Lower.card_le_generators hi g ha
  exact (Nat.mul_le_mul_left 4 hnk).trans hk

def parabolaPoint (x : ℝ) : ℝ² := !₂[x, x ^ 2]

private lemma above_parabola (t : Fin n → ℝ) :
    convexHull ℝ (Set.range (parabolaPoint ∘ t)) ⊆ {p : ℝ² | p 0 ^ 2 ≤ p 1} := by
  refine convexHull_min ?_ ?_
  · rintro _ ⟨i, rfl⟩
    exact le_refl (t i ^ 2)
  · intro x hx y hy a b ha hb hab
    have hsq : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2) := even_two.convexOn_pow
    have h := hsq.2 (Set.mem_univ (x 0)) (Set.mem_univ (y 0)) ha hb hab
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb))

/-- Even with repeated abscissas, each sampled point is extreme. -/
theorem parabola_extreme (t : Fin n → ℝ) (i : Fin n) :
    parabolaPoint (t i) ∈ (convexHull ℝ (Set.range (parabolaPoint ∘ t))).extremePoints ℝ := by
  rw [(convex_convexHull ℝ _).mem_extremePoints_iff_forall_add_sub]
  refine ⟨subset_convexHull ℝ _ ⟨i, rfl⟩, fun v hp hm ↦ ?_⟩
  have h₁ : (t i + v 0) ^ 2 ≤ t i ^ 2 + v 1 := above_parabola t hp
  have h₂ : (t i - v 0) ^ 2 ≤ t i ^ 2 - v 1 := above_parabola t hm
  have h₀ : v 0 = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith only [h₁, h₂]) (sq_nonneg _))
  rw [h₀] at h₁ h₂
  have hv : v 1 = 0 := by linarith only [h₁, h₂]
  ext j
  fin_cases j
  · exact h₀
  · exact hv

/-- The bound concerns every admissible extended formulation, with any number of equations
and in any dimension. There is no ordering requirement on the samples. -/
theorem parabola_ef_lower (t : Fin n → ℝ) (hi : AlgebraicIndependent ℚ t)
    (hf : HasExtendedFormulation (convexHull ℝ (Set.range (parabolaPoint ∘ t))) m) :
    4 * n ≤ (m + 3) ^ 2 :=
  vertex_ef_lower (convex_convexHull ℝ _) hf t hi
    (fun i ↦ ⟨_, parabola_extreme t i, 0, rfl⟩)

/-- The infimum in the original definition is attained for every nonempty planar list. -/
theorem hull_minimal_formulation (hn : 0 < n) (p : Fin n → ℝ²) :
    HasExtendedFormulation (convexHull ℝ (Set.range p))
      (extensionComplexity (convexHull ℝ (Set.range p))) := by
  apply Nat.sInf_mem (s := {m | HasExtendedFormulation (convexHull ℝ (Set.range p)) m})
  refine ⟨n + 1, formulation_of_affineWidth hn p (fun i j ↦ if i = j then 1 else 0) ?_ ?_⟩
  · intro i j
    by_cases h : i = j <;> simp [h]
  · intro a b c hf
    exact ⟨_, hf, fun i ↦ by simp [ite_mul]⟩

theorem parabola_xc_lower (t : Fin n → ℝ) (hi : AlgebraicIndependent ℚ t) :
    4 * n ≤ (extensionComplexity (convexHull ℝ (Set.range (parabolaPoint ∘ t))) + 3) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h]
  · exact parabola_ef_lower t hi (hull_minimal_formulation h _)

end PolygonXC
