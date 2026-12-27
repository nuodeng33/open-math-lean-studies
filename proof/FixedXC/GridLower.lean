module

public import FixedXC.SpatialWeakGrid
public import FixedXC.GeometricLift
import Mathlib.Data.Fintype.Powerset

/-! Counting distinct active sets of lifted points gives a logarithmic
lower bound on the formulation size for the paraboloid grid. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

/-- A list of strictly exposed generators needs distinct active sets in
any bounded extension. The lift of each generator can be chosen arbitrarily. -/
theorem HasExtendedFormulation.exposed_list_bound {d n m : ℕ} {p : Fin n → Point d}
    (h : HasExtendedFormulation (convexHull ℝ (Set.range p)) m)
    (hs : ∀ i, ∃ g : Point d →ₗ[ℝ] ℝ, ∀ j, i ≠ j → g (p i) < g (p j)) :
    n ≤ 2 ^ m := by
  classical
  obtain ⟨l, t, q, π, _, _, _, hcount, hproj⟩ := h.geometric
  let Q := convexHull ℝ (Set.range q)
  obtain ⟨f, b, hQ⟩ := presented_of_facet_count q rfl
  have ex (i : Fin n) : ∃ x ∈ Q, π x = p i := by
    change p i ∈ π '' Q
    rw [show π '' Q = _ from hproj]
    exact subset_convexHull ℝ _ (Set.mem_range_self i)
  choose x hx hπ using ex
  let active (i : Fin n) := {a | f a (x i) + b a = 0}
  have hinj : Function.Injective active := by
    intro i j he
    by_contra hne
    obtain ⟨g, hg⟩ := hs i
    have hmin : convexHull ℝ (Set.range p) ⊆ {y | g (p i) ≤ g y} := by
      refine convexHull_min ?_ (convex_halfSpace_ge g.isLinear _)
      rintro _ ⟨k, rfl⟩
      change g (p i) ≤ g (p k)
      rcases eq_or_ne i k with rfl | hik
      · exact le_rfl
      · exact (hg k hik).le
    have hz (a) (ha : f a (x i) + b a = 0) : f a (x j) + b a = 0 := by
      change a ∈ active j
      rw [← he]
      exact ha
    obtain ⟨u, hu, hplus, _⟩ := hQ.move (hx i) (hx j) hz
    have hmem : π (x i + u • (x i - x j)) ∈ convexHull ℝ (Set.range p) := by
      rw [← hproj]
      exact Set.mem_image_of_mem π hplus
    have hle : g (p i) ≤ g (π (x i + u • (x i - x j))) := hmin hmem
    rw [map_add, map_smul, map_sub, hπ, hπ, map_add, map_smul, map_sub, smul_eq_mul] at hle
    linarith only [hle, mul_neg_of_pos_of_neg hu (sub_neg.mpr (hg j hne))]
  have hc := Fintype.card_le_of_injective active hinj
  rw [Fintype.card_set, Fintype.card_fin, Fintype.card_fin] at hc
  exact hc.trans (Nat.pow_le_pow_right (by decide) hcount)

namespace Spatial.Grid

/-- Each grid point minimizes its tangent slack strictly, so a formulation
with m inequalities can project to a grid of at most 2^m points. -/
theorem vertex_lower {N m : ℕ} (e : Fin (N*N) ≃ Index N)
    (h : HasExtendedFormulation (convexHull ℝ (Set.range (point ∘ e))) m) :
    N*N ≤ 2 ^ m := by
  apply h.exposed_list_bound
  intro i
  let g : Point 3 →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 2 -
    (2 * ((e i).1.val : ℝ)) • EuclideanSpace.projₗ 0 -
    (2 * ((e i).2.val : ℝ)) • EuclideanSpace.projₗ 1
  refine ⟨g, fun j hij => ?_⟩
  have hn : 0 ≤ tangent (e i) (lift (e j)) := by
    rw [tangent_value]
    positivity
  have hp := hn.lt_of_ne (fun hz => hij (e.injective ((tangent_zero _ _).mp hz.symm)).symm)
  have eq : g (point (e j)) - g (point (e i)) = tangent (e i) (lift (e j)) := by
    rw [tangent_value]
    simp [g, point]
    ring
  exact sub_pos.mp (eq.symm ▸ hp)

end Spatial.Grid
end FixedXC
