module

public import RankCompetition.NR01.GaleFlagPlane

/-!
# A nonnegative table with paired zero entries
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

structure Diagram (α β : Type*) where
  S : α → β → ℝ
  nn : ∀ x y, 0 ≤ S x y
  row : ∀ x y, S x y = 0 → ∃! z, S x z = 0 ∧ z ≠ y
  col : ∀ x y, S x y = 0 → ∃! z, S z y = 0 ∧ z ≠ x
  rectangle : ∀ x z y w, S x y = 0 → S x w = 0 → S z y = 0 → S z w = 0 →
    x = z ∨ y = w
  plane : Submodule ℝ (β → ℝ)
  rank : finrank ℝ plane ≤ 3
  mem : ∀ x, S x ∈ plane

theorem seats_zero (x : Seats V u b) (y : Seats W v c) :
    weight x.val y.val = 0 ↔ Disjoint (support x.val) (support y.val) :=
  weight_zero_iff x.property.1.2 y.property.1.2

def table (h : Anchor V u b) (g : General V) (hd : finrank ℝ V = 6)
    (h' : Anchor W v c) (g' : General W) (hd' : finrank ℝ W = 6)
    (hf : Perp V ≤ W) : Diagram (Seats V u b) (Seats W v c) where
  S x y := weight x.val y.val
  nn x y := by
    rw [weight_apply]
    exact sum_nonneg fun k _ => mul_nonneg (x.property.1.2 k) (y.property.1.2 k)
  row := by
    intro x y he
    obtain ⟨z,hz,_,hz',_,_,hw⟩ := h.partner g hd h' g' hd' x y ((seats_zero x y).mp he)
    exact ⟨z,⟨(seats_zero x z).mpr hz',hz⟩,
      fun w hh => ((hw w).mp ((seats_zero x w).mp hh.1)).resolve_left hh.2⟩
  col := by
    intro x y he
    obtain ⟨z,hz,_,hz',_,_,hw⟩ := h'.partner g' hd' h g hd y x ((seats_zero x y).mp he).symm
    exact ⟨z,⟨(seats_zero z y).mpr hz'.symm,hz⟩,
      fun w hh => ((hw w).mp ((seats_zero w y).mp hh.1).symm).resolve_left hh.2⟩
  rectangle := by
    intro x z y w hxy hxw hzy hzw
    by_cases he : y = w
    · exact Or.inr he
    have hx := h'.endpoints g' hd' (h.support_card g hd x) y w he
      (disjoint_iff.mp ((seats_zero _ _).mp hxy)) (disjoint_iff.mp ((seats_zero _ _).mp hxw))
    have hz := h'.endpoints g' hd' (h.support_card g hd z) y w he
      (disjoint_iff.mp ((seats_zero _ _).mp hzy)) (disjoint_iff.mp ((seats_zero _ _).mp hzw))
    exact Or.inl (support_inj _ _ (hx.1.trans hz.1.symm))
  plane := V.map (evaluate W v c)
  rank := plane_bound hf h' hd hd'
  mem x := Submodule.mem_map.mpr ⟨_,((h.feasible _).mp x.property.1).1,
    funext (evaluate_apply x.val)⟩


end RankCompetition.NR01.Gale.Flag
