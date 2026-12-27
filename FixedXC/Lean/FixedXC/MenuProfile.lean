module

public import FixedXC.FiniteWitness

/-! A complete width threshold for convexified columns, with sharp finite witnesses. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

open PolygonXC.Dictionary StructureCompetition Set
open scoped Topology

namespace Library

variable {n m w j : ℕ} {K L : Set (Fin n → ℝ)}

theorem error_mono (hc : IsCompact K) (hn : K.Nonempty) (hl : IsCompact L)
    (h : K ⊆ L) (w : ℕ) (hj : 1 ≤ j) : error K w j ≤ error L w j := by
  obtain ⟨D,hD⟩ := attain hl w hj
  exact error_le_of_covers hc hn hj (D := D) (fun x hx => hD x (h hx))

theorem box_hull (hb : ∀ x ∈ K, Conic.Box x) :
    ∀ x ∈ convexHull ℝ K, Conic.Box x := by
  have hv : Convex ℝ {x : Fin n → ℝ | Conic.Box x} := by
    intro x hx y hy a b ha hb he i
    exact (convex_Icc (𝕜 := ℝ) (0:ℝ) 1) (hx i) (hy i) ha hb he
  exact fun _ hx => convexHull_min (fun x hx => hb x hx) hv hx

theorem rank_hull (K : Set (Fin n → ℝ)) :
    Set.finrank ℝ (convexHull ℝ K) = Set.finrank ℝ K := by
  apply le_antisymm _ (Set.finrank_mono (subset_convexHull _ _))
  exact Submodule.finrank_mono (Submodule.span_le.mpr
    (convexHull_min Submodule.subset_span (Submodule.span ℝ K).convex))

/-- Convexifying a matrix's columns preserves the entire one-dictionary
error curve in the width. For an arbitrary finite number of dictionaries
the first possible exact width becomes the ordinary rank. -/
theorem profile [NeZero m] (A : Matrix (Fin n) (Fin m) ℝ)
    (hb : ∀ i l, 0 ≤ A i l ∧ A i l ≤ 1) (w : ℕ) :
    let C := convexHull ℝ (range (columns A))
    error C w 1 = menuValue A w 1 ∧
    ((∃ j : ℕ, 1 ≤ j ∧ error C w j = 0) ↔ A.rank ≤ w) ∧
    (A.rank ≤ w → error C w ((max n 1)^(w-1)) = 0) ∧
    (1 ≤ w → w < A.rank →
      (∀ j : ℕ, 1 ≤ j → 0 < error C w j) ∧
      W_inf (strategy (n := n) (r := w)) C = 0 ∧
      Filter.Tendsto (error C w) Filter.atTop (𝓝 0) ∧
      ∀ j : ℕ, 1 ≤ j → IsLeast {l : ℕ | ∃ T : Finset (Fin n → ℝ),
        T.card = l ∧ T.Nonempty ∧ (T : Set (Fin n → ℝ)) ⊆ C ∧
        0 < error (T : Set (Fin n → ℝ)) w j} (j*w+1)) := by
  let K := range (columns A)
  have hK : K.Finite := finite_range _
  have hne : K.Nonempty := range_nonempty _
  have hc := hK.isCompact_convexHull ℝ
  have hn := hne.convexHull (𝕜 := ℝ)
  have hv := convex_convexHull ℝ K
  have hbox : ∀ x ∈ K, Conic.Box x := by rintro _ ⟨l,rfl⟩ i; exact hb i l
  have hh := box_hull hbox
  have hr : Set.finrank ℝ (convexHull ℝ K) = A.rank :=
    (rank_hull K).trans A.finrank_span_range_col
  have h := threshold hc hn hv hh w
  rw [hr] at h
  refine ⟨one_hull hK hne w,h.1,h.2,fun hw hlt => ?_⟩
  rw [←hr] at hlt
  obtain ⟨hp,hz,ht⟩ := only_in_the_limit hc hn hv hh hw hlt
  exact ⟨hp,hz,ht,fun _ hj => smallest_witness hv hn hh hw hlt hj⟩

end Library

end FixedXC
