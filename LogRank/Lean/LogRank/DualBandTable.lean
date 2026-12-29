module

public import LogRank.DualBandHalf
public import LogRank.DualBandThree
public import LogRank.CascadeInteractive

/-! Project the full replacement table onto actual coordinates once. The same columns and the same dimension witness the three menu values. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.DualBand

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure RealMenu StructureCompetition
variable {s j a z N l p : ℕ} {f : X → Y → Bool}

open Module

variable [Fintype X] [Fintype Y]

def Values (f : X → Y → Bool) (d : ℕ) :=
  freeMenuError f d 1 = 1/2 ∧ freeMenuError f d 2 = 1/6 ∧ freeMenuError f d 3 = 0 ∧
  (∀ k, k < d → 1/4 ≤ freeMenuError f k 2) ∧ W_inf (freeStrategy Y d) (targets f) = 0

theorem values (h : Complete f (id : Y → Y)) (hn : 4 ≤ Fintype.card Y)
    (hd : Fintype.card Y = d+1) : Values f d := by
  exact ⟨h.one (by omega) (by omega),le_antisymm (two_le f hn hd.le)
    (h.sixth (by omega)),three f (by omega) hd.le,
    fun k hk => h.quarter (by omega),freeMenu_adaptive f (by omega)⟩

def Report (f : X → Y → Bool) (d : ℕ) :=
  ∃ p : Fin (d+1) ↪ Y, Complete f p ∧
    Values (fun x i => f x (p i)) d ∧
    freeMenuError f d 1 = 1/2 ∧ 1/6 ≤ freeMenuError f d 2 ∧
    ∀ k, k < d → 1/4 ≤ freeMenuError f k 2

theorem report {p : Fin (d+1) ↪ Y} (h : Complete f p) (hd : 3 ≤ d) : Report f d := by
  have hh : Complete (fun x i => f x (p i)) id := h
  refine ⟨p,h,values hh (by simp;omega) (by simp),h.one (by simp) (by omega),
    h.sixth (by simp),fun k hk => h.quarter ?_⟩
  rw [Fintype.card_fin]
  omega

end LogRank.DualBand
