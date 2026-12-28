module

public import StructureCompetition.Physical45.Factors

/-! NIL-PHYSICAL-44. A fixed distance and volume fraction for any one complete regular central list, in ordinary coefficients. -/
@[expose] public section
namespace StructureCompetition.Physical45
open Polynomial IsolatedGaps Set Transition45 Metric MeasureTheory Topology Filter
open scoped Polynomial
noncomputable section

namespace Center

variable (y : Center) (χ : Normal → Marks45.Chart)

theorem separated_volume {w : Cubic} (hw : w 9 = 4) {K : Set Normal}
    {m : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hc : ∀ᶠ z in 𝓝 ((0 : ℝ), nil w), y.counted χ K m δ z) :
    ∃ κ ρ ε : ℝ, 0 < κ ∧ 0 < ρ ∧ 0 < ε ∧
    ∀ r : ℝ, 0 < r → r < ρ →
      ∃ U : Set Coefficients, IsOpen U ∧ U.Nonempty ∧ U ⊆ ball y.center45 r ∧
        volume U = ENNReal.ofReal κ * volume (ball y.center45 r) ∧
        ∀ z ∈ U, DistinctInputs (make (read45 z)) m ε := by
  let s := {z | y.counted χ K m δ z}
  obtain ⟨κ,ρ,B,hκ,hρ,_,ball_count⟩ := y.positive_fraction hw (s := s) hc
  obtain ⟨ε,hε,sep⟩ := y.actual_separation (χ := χ) (K := K) (m := m) B hδ
  refine ⟨κ,ρ,ε,hκ,hρ,hε,?_⟩
  intro r hr lt
  obtain ⟨U,op,ne,sub,vol,hwit⟩ := ball_count r hr lt
  refine ⟨U,op,ne,sub,vol,fun z hz => ?_⟩
  obtain ⟨P,eq,hP⟩ := hwit z hz
  rw [eq]
  exact sep _ _ hP.1 hP.2.1 (y.realize χ hP hP.2.2)

theorem volume_from_seed {w : Cubic} (hw : w 9 = 4)
    {a : ℝ} {m : ℕ} {v : Fin m → Normal}
    (h : Seed a (y.physicalMap χ) (y.physicalShape χ) (guards χ) 0 (nil w) v) :
    ∃ κ ρ ε : ℝ, 0 < κ ∧ 0 < ρ ∧ 0 < ε ∧
    ∀ r : ℝ, 0 < r → r < ρ →
      ∃ U : Set Coefficients, IsOpen U ∧ U.Nonempty ∧ U ⊆ ball y.center45 r ∧
        volume U = ENNReal.ofReal κ * volume (ball y.center45 r) ∧
        ∀ z ∈ U, DistinctInputs (make (read45 z)) m ε := by
  obtain ⟨η,L,pos,_,hs,_⟩ := shared_pair (x := v) (x' := v) h.positive h.positive
  obtain ⟨δ,hδ,ok⟩ := h.exact (L := L) pos hs
  exact y.separated_volume χ hw (K := box a η L) hδ ok

end Center

end
end StructureCompetition.Physical45
