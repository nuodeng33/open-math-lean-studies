module

public import RankCompetition.NR01.GaleFlagEdges

/-!
# Disjoint supports in a pair of normalized slices
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Filter Topology

open Slice

variable {V W : Submodule ℝ E} {u v b c x y : E} {R S : Finset (Fin 9)}

def support (x : E) : Finset (Fin 9) := (active x)ᶜ

@[simp] theorem mem_support {i : Fin 9} : i ∈ support x ↔ x i ≠ 0 := by
  rw [support,mem_compl,mem_active]

theorem support_inj (V : Submodule ℝ E) (b : E) :
    Function.Injective (fun x : Points V b => support x.val) := by
  intro x y he
  apply active_injective V b
  exact compl_injective he

theorem disjoint_iff : Disjoint (support x) (support y) ↔ support x ⊆ active y := by
  rw [Finset.disjoint_left]
  exact ⟨fun h i hi => mem_active.mpr (not_not.mp (mt mem_support.mpr (h hi))),
    fun h _ hi hj => mem_support.mp hj (mem_active.mp (h hi))⟩

theorem weight_zero_iff (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    weight x y = 0 ↔ Disjoint (support x) (support y) := by
  rw [weight_apply,disjoint_iff,sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hx i) (hy i))]
  constructor
  · intro h i hi
    exact mem_active.mpr ((mul_eq_zero.mp (h i (mem_univ _))).resolve_left (mem_support.mp hi))
  intro h i _
  by_cases he : x i = 0
  · rw [he,zero_mul]
  rw [mem_active.mp (h (mem_support.mpr he)),mul_zero]

theorem Anchor.support_card (h : Anchor V u b) (g : General V) (hd : finrank ℝ V = 6)
    (x : Points (tangent V u) b) : (support x.val).card = 4 := by
  rw [support,card_compl,Fintype.card_fin,h.active_card g hd]

theorem Anchor.disjoint_count (h : Anchor V u b) (g : General V) (hd : finrank ℝ V = 6)
    (h' : Anchor W v c) (g' : General W) (hd' : finrank ℝ W = 6)
    (x : Points (tangent V u) b) :
    let count := (univ.filter (fun y : Points (tangent W v) c =>
      Disjoint (support x.val) (support y.val))).card
    count = 0 ∨ count = 2 := by
  simp only [disjoint_iff]
  exact h'.zero_or_two g' hd' (h.support_card g hd x)

theorem Anchor.zero_count (h : Anchor V u b) (g : General V) (hd : finrank ℝ V = 6)
    (h' : Anchor W v c) (g' : General W) (hd' : finrank ℝ W = 6)
    (x : Points (tangent V u) b) :
    let count := (univ.filter (fun y : Points (tangent W v) c =>
      weight x.val y.val = 0)).card
    count = 0 ∨ count = 2 := by
  have hf : univ.filter (fun y : Points (tangent W v) c => weight x.val y.val = 0) =
      univ.filter (fun y : Points (tangent W v) c => Disjoint (support x.val) (support y.val)) :=
    filter_congr fun y _ => weight_zero_iff x.property.1.2 y.property.1.2
  rw [hf]
  exact h.disjoint_count g hd h' g' hd' x


end RankCompetition.NR01.Gale.Flag
