module

public import FixedXC.SpatialCover
public import FixedXC.SlackLift

/-!
A direct geometric criterion in every dimension. If the defining hyperplanes
contain members of a fixed family of k nonempty affine subspaces of codimension
at most three, the exact extension size is at most k times the planar bound.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Spatial

open PolygonXC Module

variable {m n d r : ℕ} {T : Type} {p : Fin n → Point d}
    {S : AffineSubspace ℝ (Point d)} {f : Fin m → Point d →ₗ[ℝ] ℝ} {b : Fin m → ℝ}

/-- A finite presentation requires factoring only the slacks on the input rows. -/
theorem from_vertices (hn : 0 < n) (h : Presented (convexHull ℝ (Set.range p)) S f b)
    (hw : Width (fun i j ↦ f j (p i) + b j) r) :
    HasExtendedFormulation (convexHull ℝ (Set.range p)) r := by
  obtain ⟨U,hu,hU⟩ := hw
  choose V hv he using hU
  let C : Set (Point d) :=
    {x | ∃ c : Fin r → ℝ, (∀ a, 0 ≤ c a) ∧
      ∀ j, f j x + b j = ∑ a, V j a * c a}
  have hC : Convex ℝ C := by
    rintro x ⟨u,h₁,he₁⟩ y ⟨v,h₂,he₂⟩ s t hs ht hst
    refine ⟨fun a ↦ s * u a + t * v a,
      fun a ↦ add_nonneg (mul_nonneg hs (h₁ a)) (mul_nonneg ht (h₂ a)), fun j ↦ ?_⟩
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc
      _ = s * (f j x + b j) + t * (f j y + b j) := by
        linarith only [congrArg (· * b j) hst]
      _ = _ := by
        rw [he₁, he₂, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsub : convexHull ℝ (Set.range p) ⊆ C := by
    refine convexHull_min ?_ hC
    rintro _ ⟨i, rfl⟩
    refine ⟨U i, hu i, fun j ↦ ?_⟩
    exact (he j i).trans (Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _))
  have ne : (convexHull ℝ (Set.range p)).Nonempty :=
    ⟨p ⟨0,hn⟩, subset_convexHull ℝ _ (Set.mem_range_self _)⟩
  exact formulation_of_slack_width ne ((Set.finite_range p).isCompact_convexHull ℝ).isBounded h
    ⟨V,hv,fun x ↦ hsub x.property⟩

/-- Every defining hyperplane contains one of the fixed centres. -/
theorem centre_bound [Fintype T] (hn : 0 < n) (h : Presented (convexHull ℝ (Set.range p)) S f b)
    (K : T → AffineSubspace ℝ (Point d)) (hk : ∀ t, (K t : Set (Point d)).Nonempty)
    (hd : ∀ t, d ≤ finrank ℝ (K t).direction + 3)
    (hit : ∀ j, ∃ t, ∀ x ∈ K t, f j x + b j = 0) :
    ∃ r : ℕ, (r : ℝ) ≤ Fintype.card T * (168 * Real.sqrt n + 5) ∧
      HasExtendedFormulation (convexHull ℝ (Set.range p)) r := by
  classical
  choose y hy using hk
  choose z hz using hit
  let G (t : T) (j : Fin m) : Point d →ₗ[ℝ] ℝ := if t = z j then f j else 0
  let M (t : T) (i : Fin n) (j : Fin m) := G t j (p i - y t)
  have eq (t i j) : M t i j = if t = z j then f j (p i) + b j else 0 := by
    by_cases hh : t = z j
    · subst t
      simp only [M,G,ite_true,map_sub]
      linarith only [hz j (y (z j)) (hy _)]
    simp [M,G,hh]
  have nonneg (t i j) : 0 ≤ M t i j := by
    rw [eq]
    split
    · exact ((h _).mp (subset_convexHull ℝ _ (Set.mem_range_self i))).2 j
    · exact le_rfl
  have hk' (t j) : (K t).direction ≤ LinearMap.ker (G t j) := by
    intro x hx
    by_cases hh : t = z j
    · subst t
      have hxy : x + y (z j) ∈ K (z j) := AffineSubspace.vadd_mem_of_mem_direction hx (hy _)
      have h₁ := hz j _ hxy
      rw [map_add] at h₁
      rw [LinearMap.mem_ker]
      simp only [G,ite_true]
      linarith only [h₁, hz j (y (z j)) (hy _)]
    simp [G,hh]
  have cost (t) : ∃ r : ℕ, (r : ℝ) ≤ 168 * Real.sqrt n + 5 ∧ Width (M t) r := by
    have hh := (K t).direction.finrank_quotient_add_finrank
    have hj : finrank ℝ (Point d) = d := by simp [Point]
    rw [hj] at hh
    have hdt := hd t
    exact quotient_width hn (fun i ↦ p i - y t) (K t).direction (by omega) (G t)
      (hk' t) (nonneg t)
  obtain ⟨r,hr,hw⟩ := width_sum Finset.univ M _ cost
  rw [Finset.card_univ] at hr
  have he : (fun i j ↦ ∑ t, M t i j) = (fun i j ↦ f j (p i) + b j) := by
    ext i j
    simp [eq]
  rw [he] at hw
  exact ⟨r,hr,from_vertices hn h hw⟩

end FixedXC.Spatial
