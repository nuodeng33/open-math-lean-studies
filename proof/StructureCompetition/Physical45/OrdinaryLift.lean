module

public import StructureCompetition.Physical45.Lists

/-! NIL-PHYSICAL-44. Lift exhaustive lists with strict guards and invertible Jacobians to ordinary polynomial input directions and actual products. -/
@[expose] public section
namespace StructureCompetition.Physical45
open Polynomial IsolatedGaps Transition45 Marks45 Metric Set MeasureTheory
open scoped Polynomial
noncomputable section

theorem original_balls {a b : ℝ} {w : Fin 11 → Cubic} {n : Fin 11 → ℕ}
    {inner : ∀ i : Fin 11, Fin i.val → Chart} {outer : ∀ i : Fin 11, Fin (n i) → Chart}
    (hi : ∀ i, OriginalList a (w i) (inner i))
    (ho : ∀ i, OriginalList b (w i) (outer i))
    (reserve : ∀ i, 3 ≤ n i) (hab : a < b) (hw : ∀ i, w i 9 = 4) (y : Center) :
    ∃ η L : ℝ, 0 < η ∧ η < L ∧ box a η L ⊆ box b η L ∧
      ∀ i : Fin 11, ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧
      ∀ u : ℝ, u ≠ 0 → ∃ σ ρ B : ℝ, 0 < σ ∧ 0 < ρ ∧ 0 < B ∧
        ∀ P ∈ ball (y.put (u • w i)) σ, ∀ r : ℝ, 0 < |r| → |r| < ρ →
          y.BoxCounts chart (box a η L) (box b η L) i.val (n i) δ ε B P r :=
  y.eleven_balls chart (inner := fun i => unchart ∘ inner i) (outer := fun i => unchart ∘ outer i)
    (fun i => (hi i).seed y) (fun i => (ho i).seed y) reserve hab hw

theorem original_volume {m : ℕ} {w : Cubic} (hw : w 9 = 4)
    {a : ℝ} {z : Fin m → Chart} (h : OriginalList a w z) (y : Center) :
    ∃ κ ρ ε : ℝ, 0 < κ ∧ 0 < ρ ∧ 0 < ε ∧
    ∀ r : ℝ, 0 < r → r < ρ →
      ∃ U : Set Coefficients, IsOpen U ∧ U.Nonempty ∧ U ⊆ ball y.center45 r ∧
        volume U = ENNReal.ofReal κ * volume (ball y.center45 r) ∧
        ∀ x ∈ U, DistinctInputs (make (read45 x)) m ε :=
  y.volume_from_seed chart hw (h.seed y)

end
end StructureCompetition.Physical45
