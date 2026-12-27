module

public import FixedXC.MenuProfile
public import FixedXC.PaddedHull
public import FixedXC.MenuLower

/-! No dimension-only bound on the number of menu entries at the threshold width. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

open PolygonXC.Dictionary StructureCompetition Set

namespace Library

/-- Even at the exact threshold width, the number of dictionaries required
for a convex polytope can be arbitrarily large at fixed rank at least three.
Its ambient dimension is allowed to grow. -/
theorem long_at_threshold {w j : ℕ} (hw : 3 ≤ w) (hj : 1 ≤ j) :
    ∃ n : ℕ, ∃ L : Set (Fin n → ℝ), L.Finite ∧ L.Nonempty ∧ (∀ x ∈ L, Conic.Box x) ∧
    let K := convexHull ℝ L
    Set.finrank ℝ K = w ∧ 0 < error K w j ∧
      error K w ((max n 1)^(w-1)) = 0 ∧
      W_inf (strategy (n := n) (r := w)) K = 0 := by
  let m := j*(w+2+1)^2 + w
  have hm : 2+1 ≤ m := by unfold m; omega
  obtain ⟨A,ha,hr,h⟩ := generic_menu_lower (d := 2) le_rfl hm
  let _ : NeZero m := ⟨by omega⟩
  have hn : w ≤ m * (2+1) := by unfold m; omega
  have hbad : 0 < menuValue A w j := by
    rw [menuValue_eq A w hj]
    apply lt_of_le_of_ne Metric.infDist_nonneg
    intro he
    rw [← menuValue_eq A w hj] at he
    have hb := h w j hj he.symm
    unfold m at hb
    omega
  let V := range (columns A)
  have hv : Set.finrank ℝ V ≤ w :=
    A.finrank_span_range_col.trans_le (hr.trans hw)
  have hb : ∀ x ∈ V, Conic.Box x := by rintro _ ⟨l,rfl⟩ i; exact ha i l
  obtain ⟨L,hL,hsub,hbL,hord⟩ := padded_hull (finite_range _) hb hv hn
  have hne := (range_nonempty (columns A)).mono hsub
  have hc := hL.isCompact_convexHull ℝ
  have hn' := hne.convexHull (𝕜 := ℝ)
  have hdim := (rank_hull L).trans hord
  have box := box_hull hbL
  refine ⟨_,L,hL,hne,hbL,hdim,?_,?_,adaptive_zero hc hn' box (by omega)⟩
  · exact hbad.trans_le (error_mono (finite_range _).isCompact (range_nonempty _)
      hc (hsub.trans (subset_convexHull ℝ L)) w hj)
  exact (threshold hc hn' (convex_convexHull _ _) box w).2 hdim.le

end Library

end FixedXC
