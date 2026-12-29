module

public import RankCompetition.TR05.JetCircuitSeed
public import RankCompetition.TR05.JetCircuitLaunch

/-!
Spatial columns available at a receiver, including the cross of its own factors.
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

namespace Layout
variable (L : Layout I)
def target (i : I) := if L.bypass i then L.side i else L.main i

structure Seen (z : I → Seed A B) (j : I) (W : Space A B) : Prop where
  radial : ∀ i k, k < L.s i → line (z i) k ∈ W
  simple : ∀ i, L.extra i = true → atom (z i) ∈ W
  hereX : ∀ k < L.s j, ∀ v, outer (dx (z j) k) v ∈ W
  hereY : ∀ k < L.s j, ∀ u, outer u (dy (z j) k) ∈ W
  endX : L.extra j = true → ∀ v, outer (z j).2.1 v ∈ W
  endY : L.extra j = true → ∀ u, outer u (z j).2.2 ∈ W
  core : ∀ i, L.target i = j → ∀ k l, k+1 < L.s i → l+1 < L.s i → shift (z i) k l ∈ W
  sendX : ∀ i, L.extra i = true → L.side i = j → ∀ k < L.s i, outer (dx (z i) k) (z i).2.2 ∈ W
  sendY : ∀ i, L.extra i = true → L.side i = j → ∀ k < L.s i, outer (z i).2.1 (dy (z i) k) ∈ W

variable {L} {z : I → Seed A B} {i j : I} {W : Space A B}
  {x : ℕ → A} {y : ℕ → B} (h : L.Seen z j W)

include h

theorem Seen.diag_in (hz : z i = sample x y (L.s i)) (k : ℕ) (hk : k < L.s i) :
    diag x y k ∈ W := by
  rw [← read_line _ _ hk,← hz]
  exact h.radial i k hk

theorem Seen.rich_in (hz : z i = sample x y (L.s i)) (ht : L.target i = j) :
    rich x y (L.s i) W := by
  refine ⟨h.diag_in hz,fun k l hk hl => ?_⟩
  rw [← read_shift _ _ hk hl,← hz]
  exact h.core i ht k l hk hl

theorem Seen.atom_in (hz : z i = sample x y (L.s i)) (he : L.extra i = true) :
    unitCell (x (L.s i)) (y (L.s i)) ∈ W := by
  rw [← read_atom,← hz]
  exact h.simple i he

variable [Fintype A] [Fintype B]

theorem Seen.here (hz : z j = sample x y (L.s j)) (hx : Distinct x (L.size j)) (hy : Distinct y (L.size j)) :
    Stock W (Fintype.card A * Fintype.card B -
      (Fintype.card A - L.size j)*(Fintype.card B - L.size j)) (axes x y (L.size j)) := by
  apply axes_stock hx hy
  · intro k hk b
    rw [← at_cell]
    by_cases h₁ : k < L.s j
    · rw [← read_x x y h₁,← hz]
      exact h.hereX k h₁ _
    have he : L.extra j = true := by unfold size at hk;split at hk <;> first | assumption | omega
    have ht := h.endX he (basisPoint b)
    rw [hz] at ht
    rw [show k = L.s j by simp [size,he] at hk;omega]
    exact ht
  intro k hk a
  rw [← at_cell]
  by_cases h₁ : k < L.s j
  · rw [← read_y x y h₁,← hz]
    exact h.hereY k h₁ _
  have he : L.extra j = true := by unfold size at hk;split at hk <;> first | assumption | omega
  have ht := h.endY he (basisPoint a)
  rw [hz] at ht
  rw [show k = L.s j by simp [size,he] at hk;omega]
  exact ht

end Layout

end Circuit

end RankCompetition.TR05.Jet
