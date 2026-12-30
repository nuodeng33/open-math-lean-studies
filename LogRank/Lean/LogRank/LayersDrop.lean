module

public import LogRank.LayersBasis
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-! Degree budgets for the rows removed by a kernel, and for the
whole table in terms of its bit rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Layers

open Finset Matrix Module LogRankConjecture

theorem drop_degree {X Y : Type} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) (d : ℕ) (P : X → Prop) [DecidablePred P]
    (E : Matrix X X ℝ) (hc : ∀ j, E.col j ∈ Halo.degree f d)
    (hz : ∀ i, P i → ∀ j, E i j = 0) :
    E.rank + finrank ℝ (Halo.degree (fun i : Subtype P => f i.val) d) ≤
      finrank ℝ (Halo.degree f d) := by
  let U := Halo.degree f d
  let L := LinearMap.funLeft ℝ ℝ (Subtype.val : Subtype P → X)
  have he := (L.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,← U.finrank_map_subtype_eq,
    Submodule.map_comap_subtype] at he
  have hm : U.map L = Halo.degree (fun i : Subtype P => f i.val) d := by
    unfold U Halo.degree
    rw [Submodule.map_span,← Set.range_comp]
    rfl
  have hk : Submodule.span ℝ (Set.range E.col) ≤ U ⊓ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    refine ⟨hc j,LinearMap.mem_ker.mpr ?_⟩
    funext i
    exact hz i.val i.property j
  have hh := Submodule.finrank_mono hk
  rw [finrank_span_range_col] at hh
  rw [hm,Nat.add_comm] at he
  exact (Nat.add_le_add_right hh _).trans_eq he

theorem degree_le_volume {X Y : Type} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) {r : ℕ} [Nonempty Y] (hr : (commMatrix f).rank ≤ r) (d : ℕ) :
    finrank ℝ (Halo.degree f d) ≤ volume r d := by
  have hs : (Paths.signed f).rank ≤ r+1 :=
    (Paths.signed_rank f).trans (Nat.succ_le_succ hr)
  obtain ⟨A,_,hA⟩ := staircase (Nat.succ_pos r) hs
  have hc := sum_card_fiberwise_eq_card_filter A (range (d+1)) Finset.card
  simp only [mem_range,Nat.lt_succ_iff] at hc
  rw [hA,← hc,volume]
  apply sum_le_sum
  intro j _
  have ht : A.filter (fun S => S.card = j) ⊆ powersetCard j univ := by
    intro S hS
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hS).2⟩
  exact (card_le_card ht).trans_eq (by rw [card_powersetCard,card_univ,Fintype.card_fin,Nat.succ_sub_one])

end LogRank.Layers
