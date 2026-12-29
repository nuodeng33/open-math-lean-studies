module

public import RankCompetition.TR05.JetLeading

/-!
Each path contributes all its radial coefficients on every row, plus the next coefficient at its distinguished row.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial RankCompetition.TR05.Group RankCompetition.TR05.Confluence

/-- A block is placed on distinct rows, with its initial row distinguished. -/
structure Placement {I : Type} (b : I → ℕ) (J : Type) where
  home : I → J
  row : ∀ i, Fin (b i) ↪ J
  first : ∀ i (j : Fin (b i)), j.val = 0 → row i j = home i

variable {K Q H R J I : Type} {E : Chart H R} {A : Chart K Q} {b : I → ℕ}
    [DecidableEq J] (s : Band.Split E A J) (D : Placement b J)
    [Fintype K] [Fintype H] [Fintype Q] [Fintype R]
    [DecidableEq H] (p : I → K → ℝ[X])

def chartSeries (x : ℝ) (i : I) := powerPath s (D.home i) (D.row i) x (p i)

def projected (x : ℝ) := (room E.mask (chartSeries s D p x) b).map (routes s)

theorem differences_in (x : ℝ) (i : I) (u : J) {j : ℕ} (hj : j < b i) :
    contrast (D.home i) u (term (basePoly A.mask (p i)) j) ∈ projected s D p x :=
  ⟨_,diff_in E (chartSeries s D p x) i (turnDir s (D.home i) u) hj,
    assigned_change (D.home i) (D.row i) x s (p i) u j⟩

theorem at_home (x : ℝ) (i : I) {j : ℕ} (hj : j ≤ b i) :
    Pi.single (D.home i) (term (basePoly A.mask (p i)) j) ∈ projected s D p x := by
  have h : expansion (D.home i) (D.row i) x (basePoly A.mask (p i)) j ∈
      projected s D p x :=
    ⟨_,base_through E.mask (chartSeries s D p x) b i hj,
      assigned_values (D.home i) (D.row i) x s (p i) j⟩
  unfold expansion at h
  apply (Submodule.add_mem_iff_left _ ?_).mp h
  apply Submodule.sum_mem
  intro k _
  apply Submodule.smul_mem
  by_cases he : k.val = 0
  · rw [D.first i k he,contrast,sub_self];exact Submodule.zero_mem _
  exact differences_in s D p x i _ (by have := k.isLt;omega)

theorem each_value (x : ℝ) (i : I) (u : J) {j : ℕ} (hj : j < b i) :
    Pi.single u (term (basePoly A.mask (p i)) j) ∈ projected s D p x := by
  have he := differences_in s D p x i u hj
  rw [contrast] at he
  exact (Submodule.sub_mem_iff_left _ (at_home s D p x i hj.le)).mp he

end RankCompetition.TR05.Jet
