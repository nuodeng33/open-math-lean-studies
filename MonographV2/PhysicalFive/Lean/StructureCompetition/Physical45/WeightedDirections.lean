module

public import StructureCompetition.Physical45.BoundedCounts

/-! Uniform direction balls for both signs of the ordinary scaling parameter. -/
@[expose] public section
namespace StructureCompetition.Physical45.Weights
open Polynomial Marks45 Set Filter Topology
open scoped Polynomial
noncomputable section

open Transition45 Metric

def SignedDirections (y : Center) (K L : Set Normal) (m n : ℕ) (δ ε : ℝ)
    (w : Cubic) (u A : ℝ) :=
  ∃ σ ρ B d e : ℝ, 0 < σ ∧ 0 < ρ ∧ 0 < B ∧ 0 < d ∧ 0 < e ∧
    ∀ P ∈ ball (y.put (u • w)) σ, ∀ r : ℝ, 0 < |r| → |r| < ρ →
      BoundedCounts y K L m n δ ε B A d e P r

theorem SignedDirections.mono {y : Center} {K L : Set Normal} {m n : ℕ}
    {δ ε u A M : ℝ} {w : Cubic} (h : SignedDirections y K L m n δ ε w u A) (le : A ≤ M) :
    SignedDirections y K L m n δ ε w u M := by
  obtain ⟨σ,ρ,B,d,e,hσ,hρ,hB,hd,he,h⟩ := h
  exact ⟨σ,ρ,B,d,e,hσ,hρ,hB,hd,he,fun P hp r hr h' => (h P hp r hr h').mono le⟩

theorem Controlled.directions {y : Center} {K L : Set Normal} {m n : ℕ}
    {δ ε : ℝ} {s : Set (ℝ × Active)} (h : Controlled y K L m n δ ε s)
    {w : Cubic} (hw : w 9 = 4) (hs : s ∈ 𝓝 ((0:ℝ),nil w)) (u : ℝ) (hu : u ≠ 0) :
    ∃ A > (0:ℝ), SignedDirections y K L m n δ ε w u A := by
  obtain ⟨σ,ρ,B,hσ,hρ,hB,ok⟩ := y.prescribed_ball hw hu hs
  obtain ⟨A,d,e,hA,hd,he,res⟩ := h B
  exact ⟨A,hA,σ,ρ,B,d,e,hσ,hρ,hB,hd,he,
    fun P hp r hr h' => res P r (abs_pos.mp hr) (ok P hp r hr h')⟩

end
end StructureCompetition.Physical45.Weights
