module

public import RankCompetition.TR05.JetRowSize

/-!
Build a full frame in one higher order from arbitrary partitions in each row. Only the row demands and lower-dimensional frames are needed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial RankCompetition.TR05.Group RankCompetition.TR05.Confluence
variable {K Q H R J I : Type} {E : Chart H R} {A : Chart K Q}
    (s : Band.Split E A J) [Fintype K] [Fintype H] [Fintype Q] [Fintype R]
    [DecidableEq J] [DecidableEq K] [DecidableEq H] [Fintype I] [Fintype J]
    {b : I → ℕ} (c : I → J)

include s in
theorem by_rows (hd : Fintype.card H + 1 = Fintype.card K + Fintype.card J)
    (hb : ∀ i, 0 < b i)
    (hr : ∀ a, FullFrame A (localSize b (fiber c a)))
    (hc : ∀ a, demand (Fintype.card K) b (fiber c a) ≤ Fintype.card Q) :
    FullFrame E b := by
  obtain ⟨x,hx⟩ := (General.all univ (P:=fun a x =>
    demand (Fintype.card K) b (fiber c a) ≤
      finrank ℝ (rowSpace A b (fiber c a) (unpack b x)))
    (fun a _ => general_row A b _ hb (hr a) (hc a))).some
  let p := unpack b x
  have h₁ := separate_rows (fun a => rowSpace A b (fiber c a) p) (front s b c p)
    (image_row s b c p hb)
  have h₂ := (sum_le_sum hx).trans (h₁.trans (Submodule.finrank_map_le _ _))
  refine ⟨family s c p,linearIndependent_iff_card_eq_finrank_span.mpr
    (le_antisymm ?_ (finrank_range_le_card _))⟩
  rw [slots_size]
  have he := total_demand c b (Fintype.card K)
  rw [← hd,mul_add,mul_one] at he
  exact le_trans (le_of_eq (show _ = ∑ a, demand (Fintype.card K) b (fiber c a) by omega)) h₂

open RankCompetition.TR05.Group.Block

variable {d : ℕ} {n : Fin d → ℕ}

/-- Lift arbitrary block partitions by one physical factor of a Segre product.
Each partition can have its own block lengths. -/
theorem add_mode (p : Full n) {S : Finset (Fin d)} {i : Fin d} (hi : i ∉ S)
    (c : I → Fin (n i)) (hb : ∀ j, 0 < b j)
    (hr : ∀ a, FullFrame (chart p S) (localSize b (fiber c a)))
    (hc : ∀ a, demand (∑ j ∈ S, (n j - 1)) b (fiber c a) ≤ ∏ j ∈ S, n j) :
    FullFrame (chart p (insert i S)) b := by
  refine by_rows (Band.Insert.frame p S i hi) c ?_ hb hr ?_
  · rw [card_coord,card_coord,Fintype.card_fin,sum_insert hi]
    have := (p i).isLt
    omega
  rw [card_coord,card_cell]; exact hc

end RankCompetition.TR05.Jet
