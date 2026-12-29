module

public import RankCompetition.TR05.JetRowCost
public import RankCompetition.TR05.JetEnrich

/-!
Ordinary tangent independence at the active centers and the dimension count in each row imply a full frame after adding a factor.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial RankCompetition.TR05.Group RankCompetition.TR05.Confluence
variable {K Q H R J I : Type} {E : Chart H R} {A : Chart K Q} {b : I → ℕ}
    [DecidableEq J] (s : Band.Split E A J) (D : Placement b J)
    [Fintype K] [Fintype H] [Fintype Q] [Fintype R]
    [DecidableEq H] [DecidableEq K] [Fintype I] [Fintype J]

include s in
theorem by_placement (hh : 0 < Fintype.card K)
    (he : Fintype.card H = Fintype.card J + (Fintype.card K - 1))
    (ho : ∀ a, Ordinary A (participants D a).card)
    (hc : ∀ a, rowCost D (Fintype.card K) a ≤ Fintype.card Q) :
    FullFrame E b := by
  let u := fun i => b i + 1
  have good (a : J) : General (fun x => rowCost D (Fintype.card K) a ≤
      finrank ℝ (pool A (activeDepth (participants D a)) (radialCount D a) (unpack u x))) :=
    enriched A _ (radialCount D a) u (at_least_two D a)
      (fun i => by unfold radialCount u;split <;> omega) (ho a)
      (rowCost_eq D hh a) (hc a)
  obtain ⟨x,hx⟩ := (General.all univ (fun a _ => good a)).some
  let p := unpack u x
  let W a := pool A (activeDepth (participants D a)) (radialCount D a) p
  have hl := separate_rows W (limiting s D p) (partial_row s D p)
  obtain ⟨t,_,ht⟩ := choose_parameter (fun t : ℝ => projected s D p t⁻¹)
  have hs := (sum_le_sum hx).trans (hl.trans ht)
  rw [rowCost_sum,← he] at hs
  refine ⟨chartSeries s D p t⁻¹,linearIndependent_iff_card_eq_finrank_span.mpr
    (le_antisymm ?_ (finrank_range_le_card _))⟩
  rw [slots_size]
  exact hs.trans (Submodule.finrank_map_le _ _)

open RankCompetition.TR05.Group.Block
variable {d : ℕ} {n : Fin d → ℕ}

theorem add_by_placement (p : Full n) {S : Finset (Fin d)} {i : Fin d}
    (hi : i ∉ S) (P : Placement b (Fin (n i))) (hh : 0 < ∑ j ∈ S, (n j - 1))
    (ho : ∀ a, Ordinary (chart p S) (participants P a).card)
    (hc : ∀ a, rowCost P (∑ j ∈ S, (n j - 1)) a ≤ ∏ j ∈ S, n j) :
    FullFrame (chart p (insert i S)) b := by
  refine by_placement (Band.Insert.frame p S i hi) P ?_ ?_ ho ?_
  · rw [card_coord]; exact hh
  · rw [card_coord,card_coord,Fintype.card_fin,sum_insert hi]
    have := (p i).isLt
    omega
  rw [card_coord,card_cell]; exact hc

end RankCompetition.TR05.Jet
