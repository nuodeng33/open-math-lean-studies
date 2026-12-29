module

public import RankCompetition.TR05.JetCircuitSites

/-!
Recover the square grid with one diagonal sum per degree and adjacent differences along every diagonal.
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

variable (x : ℕ → A) (y : ℕ → B)

def diag (k : ℕ) : Grid A B := ∑ i ∈ range (k+1), unitCell (x i) (y (k-i))

def stepped (s : ℕ) : Region A B := fun a b =>
  rect x y s s a b ∧ (a = x (s-1) → b = y (s-1) → s = 1)

def rich (s : ℕ) (W : Space A B) : Prop :=
  (∀ k < s, diag x y k ∈ W) ∧ ∀ i j, i+1 < s → j+1 < s →
    unitCell (x (i+1)) (y j) - unitCell (x i) (y (j+1)) ∈ W

variable {x y} {W : Space A B}

theorem rich.run (h : rich x y s W) (i j : ℕ) (he : i+j < s) :
    W.mkQ (unitCell (x i) (y j)) = W.mkQ (unitCell (x 0) (y (i+j))) := by
  induction i generalizing j with
  | zero => rw [zero_add]
  | succ i ih =>
    have hm : W.mkQ (unitCell (x (i+1)) (y j) - unitCell (x i) (y (j+1))) = 0 :=
      (Submodule.Quotient.mk_eq_zero W).mpr (h.2 i j (by omega) (by omega))
    rw [map_sub] at hm
    rw [sub_eq_zero.mp hm,ih _ (by omega),show i+(j+1)=i.succ+j by omega]

theorem rich.zero (h : rich x y s W) (j : ℕ) (hj : j < s) :
    unitCell (x 0) (y j) ∈ W := by
  have hu : W.mkQ (diag x y j) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr (h.1 _ hj)
  have he : ∀ i ∈ range (j+1), W.mkQ (unitCell (x i) (y (j-i))) =
      W.mkQ (unitCell (x 0) (y j)) := by
    intro i hi
    have := mem_range.mp hi
    rw [h.run _ _ (by omega),show i+(j-i)=j by omega]
  rw [diag,map_sum,sum_congr rfl he,sum_const,card_range,← Nat.cast_smul_eq_nsmul ℝ] at hu
  exact (Submodule.Quotient.mk_eq_zero W).mp ((smul_eq_zero.mp hu).resolve_left (by positivity))

theorem rich.cover (h : rich x y s W) (hs : 0 < s)
    (he : ∀ i, 0 < i → i < s → unitCell (x i) (y (s-1)) ∈ W) (i j : ℕ) (hi : i < s)
    (hj : j < s) : unitCell (x i) (y j) ∈ W := by
  induction i generalizing j with
  | zero => exact h.zero j hj
  | succ i ih =>
    by_cases hu : j+1 < s
    · have hd := h.2 i j hi hu
      exact (W.sub_mem_iff_left (ih _ (by omega) hu)).mp hd
    rw [show j=s-1 by omega]
    exact he _ (by omega) hi

end Circuit

end RankCompetition.TR05.Jet
