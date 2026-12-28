module

public import StructureCompetition.Physical45.PackedHeads

/-! The row system characterizes equality to the prescribed nilpotent target exactly. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Set Filter Topology Transition45
noncomputable section

open Polynomial Marks45
open scoped Polynomial

def Rows (u : Eleven) (f g : ℕ → ℝ) (w : Cubic) : Prop :=
  ∀ i j : ℕ, j < 4 → 3 ≤ 4*i+j → 4*i+j ≤ 42 → 4*i+j ≠ 4 →
    target u f g (i+12*j) = if hj : j = 3 ∧ i < 10 then w ⟨i,hj.2⟩ else 0

lemma rows_iff (z : Marks45.Chart) (w : Cubic) :
    model 0 z = nil w ↔ Rows z.1 (hi z) (lo z) w := by
  refine ⟨fun h i j h1 h2 h3 h4 => at_slot h i j h1 ⟨h2,h3,h4⟩,?_⟩
  intro h
  funext a
  obtain ⟨l,b,n⟩ := slot_bounds a
  have he := h (slot a / 4) (slot a % 4) (by omega) (by omega) (by omega) (by omega)
  rw [packed_model,target_eq]
  exact he

def AtShape (g : ℕ → ℝ) := g 4 = -1 ∧ g 3 = 1 ∧ g 2 = 0 ∧ g 1 = -1

lemma pure_iff (z : Marks45.Chart) : shape 0 z = centralShape ↔ AtShape (lo z) := by
  constructor
  · intro he
    have h := fun i => (packed_shape z i).symm.trans (congrFun he i)
    exact ⟨h 0,h 1,h 2,h 3⟩
  rintro ⟨a,b,c,d⟩
  funext i
  rw [packed_shape]
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d

end
end StructureCompetition.Physical45.Radial
