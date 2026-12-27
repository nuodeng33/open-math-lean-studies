module

public import FixedXC.MenuHull
public import FixedXC.ConicMenu
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! Exact finite menu thresholds on a convex target, including non-attainment at every finite budget. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

open PolygonXC.Dictionary StructureCompetition Set
open scoped Topology

namespace Library

variable {n m w j : ℕ} {K : Set (Fin n → ℝ)}

theorem nonnegative (hc : IsCompact K) (hn : K.Nonempty) (w : ℕ) (hj : 1 ≤ j) :
    0 ≤ error K w j := by
  let _ : Nonempty (Dict n w) := ⟨Conic.zeroDict _ _⟩
  exact (W_inf_nonneg _ hc hn).trans (W_inf_le_W _ hc hn strategy_ne hj)

/-- For a compact convex target inside the cube, the first width with
some exact finite library is precisely the dimension of its linear span. -/
theorem threshold (hc : IsCompact K) (hn : K.Nonempty) (hv : Convex ℝ K)
    (hb : ∀ x ∈ K, Conic.Box x) (w : ℕ) :
    ((∃ j : ℕ, 1 ≤ j ∧ error K w j = 0) ↔ Set.finrank ℝ K ≤ w) ∧
    (Set.finrank ℝ K ≤ w → error K w ((max n 1)^(w-1)) = 0) := by
  have hj : 1 ≤ (max n 1)^(w-1) := Conic.count_pos n w
  have h : Set.finrank ℝ K ≤ w → error K w ((max n 1)^(w-1)) = 0 := by
    intro hw
    obtain ⟨D,_,hD⟩ := finite_conic_menu (Submodule.span ℝ K) hw
    apply le_antisymm _ (nonnegative hc hn w hj)
    refine error_le_of_covers hc hn hj (D := D) ?_
    intro x hx
    obtain ⟨i,a,_,ha⟩ := hD x (Submodule.subset_span hx) (hb x hx)
    exact ⟨i,a,dist_le_zero.mpr ha.symm⟩
  exact ⟨⟨fun ⟨_,hj',he⟩ => necessary hc hn hv hj' he,fun hw => ⟨_,hj,h hw⟩⟩,h⟩

theorem adaptive_zero (hc : IsCompact K) (hn : K.Nonempty)
    (hb : ∀ x ∈ K, Conic.Box x) (hw : 1 ≤ w) :
    W_inf (strategy (n := n) (r := w)) K = 0 := by
  let S := strategy (n := n) (r := w)
  obtain ⟨x,hx,he,_⟩ := exists_max_infDist_globalClosure S hc hn
  let d : Dict n w := fun i _ => ⟨x i,hb x hx i⟩
  let p : Fin w := ⟨0,hw⟩
  let a : Coef w := fun i => if i = p then ⟨1,by constructor <;> norm_num⟩
    else ⟨0,by constructor <;> norm_num⟩
  have h : readout d a = x := by
    ext i
    unfold readout
    rw [Finset.sum_eq_single p]
    · simp [a,d]
    · intro k _ hk
      simp [a,hk]
    · simp
  exact he.symm.trans (Metric.infDist_zero_of_mem
    (show x ∈ globalClosure S from subset_closure (mem_iUnion.mpr ⟨d,⟨a,h⟩⟩)))

theorem only_in_the_limit (hc : IsCompact K) (hn : K.Nonempty)
    (hv : Convex ℝ K) (hb : ∀ x ∈ K, Conic.Box x) (hw : 1 ≤ w)
    (hlt : w < Set.finrank ℝ K) :
    (∀ j : ℕ, 1 ≤ j → 0 < error K w j) ∧
      W_inf (strategy (n := n) (r := w)) K = 0 ∧
      Filter.Tendsto (error K w) Filter.atTop (𝓝 0) := by
  let _ : Nonempty (Dict n w) := ⟨Conic.zeroDict _ _⟩
  have hz := adaptive_zero hc hn hb hw
  refine ⟨fun j hj => lt_of_le_of_ne (nonnegative hc hn w hj)
    (fun h => hlt.not_ge (necessary hc hn hv hj h.symm)),hz,?_⟩
  rw [←hz]
  exact tendsto_W_atTop _ hc hn strategy_ne

end Library

end FixedXC
