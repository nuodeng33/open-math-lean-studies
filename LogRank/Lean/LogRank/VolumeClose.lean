module

public import LogRank.VolumeApprox

/-! A single low-dimensional real strategy controls a submatrix even when coefficients depend freely on the row. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Volume

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real


open RealMenu
variable [Fintype X] [Fintype Y] {g : X → Y → Bool} {δ : ℝ}

theorem close_rows (hr : (commMatrix g).rank ≤ r) (i : FreeIndex Y q)
    (hd : 0 ≤ δ) {A : Finset X} (ha : A ⊆ nearRows g i δ) :
    nuclear (Paths.signed (strip g A)) ≤ areaRoot ↥A Y * price r q δ := by
  choose z hz he using fun x : A => nearRows_approx g i δ x.val (ha x.property)
  let M := Matrix.of z
  have hs : Submodule.span ℝ (Set.range M.row) ≤ i.val := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,rfl⟩
    exact hz x
  have hm : M.rank ≤ q := by
    rw [← Matrix.finrank_span_range_row]
    exact (Submodule.finrank_mono hs).trans i.property
  apply approx ((rank_pullInputs g (Subtype.val : A → X) id).trans hr) hm hd
  intro x y
  exact (Real.dist_eq _ _ ▸ dist_le_pi_dist ((bitMatrix g).row x.val) (z x) y).trans (he x).le

end LogRank.Volume
