module

public import RankCompetition.TR05.JetCircuitDiagonals

/-!
A full radial list and the interior differences leave exactly s − 1 positions to fill. No column uses the final corner for s > 1.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group
namespace Circuit
open Polynomial
variable {I A B : Type} {s d r : ℕ}

variable {x : ℕ → A} {y : ℕ → B} {W : Space A B}

theorem rich.on_step (h : rich x y s W) (hx : Distinct x s) (hy : Distinct y s) :
    rich x y s (W ⊓ onGrid (stepped x y s)) := by
  have hu (i j : ℕ) (hi : i < s) (hj : j < s)
      (hk : i < s-1 ∨ j < s-1 ∨ s = 1) : unitCell (x i) (y j) ∈ onGrid (stepped x y s) := by
    apply cell_on
    refine ⟨⟨⟨i,hi,rfl⟩,⟨j,hj,rfl⟩⟩,fun he hf => ?_⟩
    have h₁ := hx i hi (s-1) (by omega) he
    have h₂ := hy j hj (s-1) (by omega) hf
    omega
  constructor
  · intro k hk
    refine ⟨h.1 k hk,Submodule.sum_mem _ ?_⟩
    intro i hi
    have := mem_range.mp hi
    exact hu i (k-i) (by omega) (by omega) (by omega)
  intro i j hi hj
  exact ⟨h.2 i j hi hj,Submodule.sub_mem _ (hu _ _ hi (by omega) (by omega))
    (hu _ _ (by omega) hj (by omega))⟩

variable [Fintype A] [Fintype B]

theorem rich.count (h : rich x y s W) (hs : 0 < s) (hx : Distinct x s) (hy : Distinct y s) :
    s+(s-1)^2 ≤ finrank ℝ W := by
  let f (i : Fin (s-1)) := unitCell (x (i.val+1)) (y (s-1))
  let U := Submodule.span ℝ (Set.range f)
  have hc : finrank ℝ U ≤ s-1 := (finrank_range_le_card f).trans_eq (Fintype.card_fin _)
  have he : rich x y s (W ⊔ U) :=
    ⟨fun k hk => (show W ≤ W ⊔ U from le_sup_left) (h.1 k hk),
      fun i j hi hj => (show W ≤ W ⊔ U from le_sup_left) (h.2 i j hi hj)⟩
  have ha (i : ℕ) (hi : 0 < i) (hi' : i < s) : unitCell (x i) (y (s-1)) ∈ W ⊔ U := by
    apply (show U ≤ W ⊔ U from le_sup_right)
    apply Submodule.subset_span
    exact ⟨⟨i-1,by omega⟩,by dsimp [f];rw [show i-1+1=i by omega]⟩
  have h₁ := (rect_rank (W:=W ⊔ U) hx hy (fun i hi j hj => he.cover hs ha i j hi hj)).rank
  have h₂ := Submodule.finrank_add_le_finrank_add_finrank W U
  have h₃ : s+(s-1)^2+(s-1) = s*s := by
    obtain ⟨q,rfl⟩ : ∃ q, s=q+1 := ⟨s-1,by omega⟩
    rw [Nat.add_sub_cancel];ring
  omega

theorem rich.stock (h : rich x y s W) (hs : 0 < s) (hx : Distinct x s) (hy : Distinct y s) :
    Stock W (s+(s-1)^2) (stepped x y s) :=
  of_grid ((h.on_step hx hy).count hs hx hy)

end Circuit

end RankCompetition.TR05.Jet
