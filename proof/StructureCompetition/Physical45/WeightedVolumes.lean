module

public import StructureCompetition.Physical45.WeightedDirections

/-! Ordinary target balls retain a positive volume fraction with uniform raw weights. -/
@[expose] public section
namespace StructureCompetition.Physical45.Weights
open Polynomial Marks45 Set Filter Topology
open scoped Polynomial
noncomputable section

open Transition45 Metric MeasureTheory IsolatedGaps

def Fraction (y : Center) (K L : Set Normal) (m n : ℕ) (δ ε A : ℝ) :=
  ∃ κ ρ B d e : ℝ, 0 < κ ∧ 0 < ρ ∧ 0 < B ∧ 0 < d ∧ 0 < e ∧
    ∀ r : ℝ, 0 < r → r < ρ →
      ∃ U : Set Coefficients, IsOpen U ∧ U.Nonempty ∧ U ⊆ ball y.center45 r ∧
        volume U = ENNReal.ofReal κ * volume (ball y.center45 r) ∧
        ∀ z ∈ U, ∃ P : Ambient, make (read45 z) = y.raw P r ∧
          BoundedCounts y K L m n δ ε B A d e P r

theorem Fraction.mono {y : Center} {K L : Set Normal} {m n : ℕ}
    {δ ε A M : ℝ} (h : Fraction y K L m n δ ε A) (le : A ≤ M) :
    Fraction y K L m n δ ε M := by
  obtain ⟨κ,ρ,B,d,e,hκ,hρ,hB,hd,he,h⟩ := h
  refine ⟨κ,ρ,B,d,e,hκ,hρ,hB,hd,he,fun r hr lt => ?_⟩
  obtain ⟨U,op,ne,sub,eq,all⟩ := h r hr lt
  refine ⟨U,op,ne,sub,eq,fun z hz => ?_⟩
  obtain ⟨P,hp,ok⟩ := all z hz
  exact ⟨P,hp,ok.mono le⟩

theorem Controlled.volume {y : Center} {K L : Set Normal} {m n : ℕ}
    {δ ε : ℝ} {s : Set (ℝ × Active)} (h : Controlled y K L m n δ ε s)
    {w : Cubic} (hw : w 9 = 4) (hs : s ∈ 𝓝 ((0:ℝ),nil w)) :
    ∃ A > (0:ℝ), Fraction y K L m n δ ε A := by
  obtain ⟨κ,ρ,B,hκ,hρ,hB,ok⟩ := y.positive_fraction hw hs
  obtain ⟨A,d,e,hA,hd,he,res⟩ := h B
  refine ⟨A,hA,κ,ρ,B,d,e,hκ,hρ,hB,hd,he,fun r hr lt => ?_⟩
  obtain ⟨U,op,ne,sub,eq,all⟩ := ok r hr lt
  refine ⟨U,op,ne,sub,eq,fun z hz => ?_⟩
  obtain ⟨P,hp,valid⟩ := all z hz
  exact ⟨P,hp,res P r hr.ne' valid⟩

end
end StructureCompetition.Physical45.Weights
