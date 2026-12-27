module

public import FixedXC.Slice
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Realizing a bounded extension from a graph whose nonnegative coordinates
have a continuous total mass on the projected set. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Graph

open scoped Matrix

variable {d r : ℕ}

abbrev Space (d r : ℕ) := Fin (d+r) → ℝ

def base (d r : ℕ) : Space d r →ₗ[ℝ] Point d where
  toFun z := WithLp.toLp 2 (fun i ↦ z (Fin.castAdd r i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def extra (d r : ℕ) : Space d r →ₗ[ℝ] (Fin r → ℝ) where
  toFun z i := z (Fin.natAdd d i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def lift {P : Set (Point d)} (c : P → Fin r → ℝ) (x : P) : Space d r :=
  Fin.append (fun i ↦ x.val i) (c x)

@[simp] theorem base_lift {P : Set (Point d)} (c : P → Fin r → ℝ) (x : P) :
    base d r (lift c x) = x.val := by
  ext i
  exact Fin.append_left (fun j ↦ x.val j) (c x) i

@[simp] theorem extra_lift {P : Set (Point d)} (c : P → Fin r → ℝ) (x : P) :
    extra d r (lift c x) = c x := by
  funext k
  exact Fin.append_right (fun j ↦ x.val j) (c x) k

private theorem graph_bounded {P : Set (Point d)} (hb : Bornology.IsBounded P)
    {F : Point d → ℝ} (hc : Continuous F) {Q : Set (Space d r)}
    (h : ∀ z ∈ Q, base d r z ∈ P ∧ 0 ≤ extra d r z ∧
      ∑ k, extra d r z k = F (base d r z)) :
    Bornology.IsBounded Q := by
  have hK := hb.isCompact_closure
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (EuclideanSpace.equiv (Fin d) ℝ).continuous.continuousOn
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  let R := max 0 (max C B)
  have hr : 0 ≤ R := le_max_left _ _
  have hrC : C ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hrB : B ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨R, fun z hz ↦ ?_⟩
  obtain ⟨hx, hz₀, hs⟩ := h z hz
  have hx' := subset_closure hx
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr]
  intro i
  refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) i
  · exact (pi_norm_le_iff_of_nonneg hr).mp ((hC _ hx').trans hrC) j
  · change ‖extra d r z k‖ ≤ R
    rw [Real.norm_eq_abs, abs_of_nonneg (hz₀ k)]
    have hm : F (base d r z) ≤ B := (le_abs_self _).trans (hB _ hx')
    exact (Finset.single_le_sum (fun t _ ↦ hz₀ t) (Finset.mem_univ k)).trans
      (hs.trans_le (hm.trans hrB))

/-- Only the extra coordinates are constrained to be nonnegative.
Their common sum controls all of them even if the coefficient map is discontinuous. -/
theorem extension {P : Set (Point d)} (hne : P.Nonempty) (hb : Bornology.IsBounded P)
    (c : P → Fin r → ℝ) (hnn : ∀ x, 0 ≤ c x)
    {F : Point d → ℝ} (hc : Continuous F)
    (h : ∀ z ∈ affineSpan ℝ (Set.range (lift c)), 0 ≤ extra d r z →
      base d r z ∈ P ∧ ∑ k, extra d r z k = F (base d r z)) :
    HasExtendedFormulation P r := by
  let S := affineSpan ℝ (Set.range (lift c))
  have hm (x : P) : lift c x ∈ S := subset_affineSpan ℝ _ (Set.mem_range_self _)
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨E, b, he⟩ := affine_equations S (hm ⟨x₀, hx₀⟩)
  let A := -(extra d r).toMatrix'
  let Q : Set (Space d r) := {z | A *ᵥ z ≤ 0 ∧ E *ᵥ z = b}
  have hQ (z : Space d r) : z ∈ Q ↔ 0 ≤ extra d r z ∧ z ∈ S := by
    simp [Q, A, Matrix.neg_mulVec, he]
  have inc (x : P) : lift c x ∈ Q :=
    (hQ _).mpr ⟨by rw [extra_lift]; exact hnn x, hm x⟩
  refine ⟨d+r, d+r, A, 0, E, b, base d r, ⟨_, inc ⟨x₀, hx₀⟩⟩,
    graph_bounded (Q := Q) hb hc ?_, Set.Subset.antisymm ?_ ?_⟩
  · intro z hz
    obtain ⟨hp, hs⟩ := (hQ z).mp hz
    obtain ⟨ht, heq⟩ := h z hs hp
    exact ⟨ht, hp, heq⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hp, hs⟩ := (hQ z).mp hz
    exact (h z hs hp).1
  · intro x hx
    exact ⟨_, inc ⟨x,hx⟩, base_lift c _⟩

end FixedXC.Graph
