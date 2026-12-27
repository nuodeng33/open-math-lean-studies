module

public import StructureCompetition.Physical45.CountFactors

/-! NIL-PHYSICAL-44. All eleven ordinary counts from eleven pairs of exhaustive central lists. Coordinates of both boxes stay fixed. -/
@[expose] public section
namespace StructureCompetition.Physical45
open Polynomial IsolatedGaps Set Transition45 Filter Topology Metric
open scoped Polynomial
noncomputable section

namespace Center

variable (y : Center) (χ : Normal → Marks45.Chart)

structure BoxCounts (K L : Set Normal) (m n : ℕ) (δ ε B : ℝ) (P : Ambient) (r : ℝ) : Prop where
  bounded : y.Good P r B
  first : y.Realized χ K m δ P r
  second : y.Realized χ L n ε P r
  outer : 3 ≤ n
  genuine : (y.raw P r).natDegree = 44 ∧
    ∃ R, PencilSelection.Program PencilSelection.initial 7 R ∧ y.raw P r ∈ R

variable {a b : ℝ} {w : Fin 11 → Cubic} {n : Fin 11 → ℕ}
  {inner : ∀ i : Fin 11, Fin i.val → Normal} {outer : ∀ i : Fin 11, Fin (n i) → Normal}

def scenario (K L : Set Normal) (m n : ℕ) (δ ε : ℝ) : Set (ℝ × Active) :=
  {d | y.counted χ K m δ d ∧ y.counted χ L n ε d}

theorem both_boxes {K L : Set Normal} {m n : ℕ} {δ ε r B : ℝ} {P : Ambient}
    (h : y.Valid P r B (y.scenario χ K L m n δ ε)) (hn : 3 ≤ n) :
    y.BoxCounts χ K L m n δ ε B P r := by
  have first := y.realize χ h h.2.2.1
  have second := y.realize χ h h.2.2.2
  exact ⟨h.1,first,second,hn,second.has_program (by omega)⟩

theorem eleven_balls
    (hi : ∀ i, Seed a (y.physicalMap χ) (y.physicalShape χ) (guards χ)
      0 (nil (w i)) (inner i))
    (ho : ∀ i, Seed b (y.physicalMap χ) (y.physicalShape χ) (guards χ)
      0 (nil (w i)) (outer i))
    (reserve : ∀ i, 3 ≤ n i) (hab : a < b) (hw : ∀ i, w i 9 = 4) :
    ∃ η L : ℝ, 0 < η ∧ η < L ∧ box a η L ⊆ box b η L ∧
      ∀ i : Fin 11, ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧
      ∀ u : ℝ, u ≠ 0 → ∃ σ ρ B : ℝ, 0 < σ ∧ 0 < ρ ∧ 0 < B ∧
        ∀ P ∈ ball (y.put (u • w i)) σ, ∀ r : ℝ, 0 < |r| → |r| < ρ →
          y.BoxCounts χ (box a η L) (box b η L) i.val (n i) δ ε B P r := by
  obtain ⟨η,L,hη,hl,sub,h⟩ := common_boxes hi ho reserve hab
  refine ⟨η,L,hη,hl,sub,fun i => ?_⟩
  obtain ⟨δ,ε,hδ,hε,good⟩ := h i
  refine ⟨δ,ε,hδ,hε,fun u hu => ?_⟩
  have hs : y.scenario χ (box a η L) (box b η L) i.val (n i) δ ε ∈ 𝓝 (0,nil (w i)) :=
    good.mono (fun _ hz => ⟨hz.1,hz.2.1⟩)
  obtain ⟨σ,ρ,B,hσ,hρ,hB,hit⟩ := y.prescribed_ball (hw i) hu hs
  exact ⟨σ,ρ,B,hσ,hρ,hB,fun P hP r hr h' => y.both_boxes χ (hit P hP r hr h') (reserve i)⟩

end Center

end
end StructureCompetition.Physical45
