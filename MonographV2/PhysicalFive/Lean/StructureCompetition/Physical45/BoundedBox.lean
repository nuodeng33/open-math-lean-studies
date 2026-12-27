module

public import StructureCompetition.Physical45.UniformRaw

/-! Every root in the box is realized with the displayed ordinary inputs and bounded raw weights. -/
@[expose] public section
namespace StructureCompetition.Physical45.Weights
open Polynomial Marks45 Set Filter Topology
open scoped Polynomial
noncomputable section

open Transition45

def RealWeights (y : Center) (K : Set Normal) (A : ℝ) (P : Ambient) (r : ℝ) :=
  ∀ x ∈ y.actualRoots chart K P r, Uses y P r (chart x) A ∧
    LastProduct (y.raw P r) (upperActual y P r (chart x)) (y.lowerActual P r (chart x))

theorem RealWeights.mono {y : Center} {K L : Set Normal} {A B : ℝ} {P : Ambient} {r : ℝ}
    (h : RealWeights y L A P r) (sub : K ⊆ L) (le : A ≤ B) : RealWeights y K B P r := by
  intro x hx
  obtain ⟨u,v⟩ := h x ⟨sub hx.1,hx.2⟩
  exact ⟨Seven.mono u le,v⟩

def safe (y : Center) (K : Set Normal) (C : Set Marks45.Chart) : Set (ℝ × Active) :=
  {d | ∀ x ∈ K, y.physicalMap chart (d.1,x) = d.2 → chart x ∈ C}

theorem every_root (y : Center) (B : ℝ) (K : Set Normal)
    {C : Set Marks45.Chart} (hk : IsCompact C) (hs : ∀ x ∈ C, Strict x) :
    ∃ A > (0:ℝ), ∀ (P : Ambient) (r : ℝ), y.Good P r B → r ≠ 0 →
      y.ordinaryPair P r ∈ safe y K C → RealWeights y K A P r := by
  obtain ⟨A,hA,bound⟩ := uniform_raw y B hk hs
  refine ⟨A,hA,fun P r hg hr h x hx => ?_⟩
  have hτ := y.scale_ne hg.regular hr
  have hz := h x hx.1 hx.2
  have he := (y.adjust_iff hg.leading hτ _).mp ((y.root_iff hτ).mp hx.2)
  refine ⟨bound _ _ hg hr _ hz hx.2,?_⟩
  rw [← y.actual_restore hg.leading (chart x)]
  exact last_restored y.a y.b y.c (y.scale P r) (Center.undoTime P r) (hs _ hz) he hg.leading

theorem safe_near {a η : ℝ} {m : ℕ} {w : Cubic} {z : Fin m → Marks45.Chart}
    (h : OriginalList a w z) (y : Center) (hη : 0 < η) (L : ℝ) :
    ∃ C : Set Marks45.Chart, IsCompact C ∧ (∀ x ∈ C, Strict x) ∧
      safe y (box a η L) C ∈ 𝓝 ((0:ℝ),nil w) :=
  confined h y hη L

end
end StructureCompetition.Physical45.Weights
