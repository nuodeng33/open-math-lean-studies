module

public import Mathlib.Tactic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace SignCompetition.Four

def chamber : Set (ℝ × ℝ × ℝ) := {x | x.1 ≠ 0 ∨ x.2.1 * x.2.2 ≠ 0}

theorem chamber_open : IsOpen chamber := by
  change IsOpen ({x : ℝ × ℝ × ℝ | x.1 ≠ 0} ∪ {x | x.2.1 * x.2.2 ≠ 0})
  exact (isOpen_ne_fun continuous_fst continuous_const).union
    (isOpen_ne_fun (by fun_prop) continuous_const)

theorem chamber_dense : Dense chamber := by
  have h : Dense {x : ℝ × ℝ × ℝ | x.1 ≠ 0} :=
    (dense_compl_singleton (0 : ℝ)).preimage isOpenMap_fst
  exact h.mono fun _ hx => Or.inl hx

/-- A nonzero first coordinate leaves the last pair free, and conversely
a nonzero product of the last pair leaves the first coordinate free. -/
theorem chamber_pathConnected : IsPathConnected chamber := by
  have line (y : ℝ × ℝ) (hy : y.1 * y.2 ≠ 0) (a b : ℝ) :
      JoinedIn chamber (a, y) (b, y) := by
    have h := isPathConnected_range (f := fun r : ℝ => (r, y)) (by fun_prop)
    refine (h.joinedIn _ ⟨a, rfl⟩ _ ⟨b, rfl⟩).mono ?_
    rintro _ ⟨r, rfl⟩
    exact Or.inr hy
  have plane (a : ℝ) (ha : a ≠ 0) (y z : ℝ × ℝ) :
      JoinedIn chamber (a, y) (a, z) := by
    have h := isPathConnected_range (f := fun w : ℝ × ℝ => (a, w)) (by fun_prop)
    refine (h.joinedIn _ ⟨y, rfl⟩ _ ⟨z, rfl⟩).mono ?_
    rintro _ ⟨w, rfl⟩
    exact Or.inl ha
  refine ⟨(1, 1, 1), Or.inl one_ne_zero, ?_⟩
  rintro ⟨a, y⟩ (ha | hy)
  · exact (line (1, 1) (by norm_num) 1 a).trans (plane a ha _ y)
  · exact (plane 1 one_ne_zero (1, 1) y).trans (line y hy 1 a)

theorem chamber_connected : IsConnected chamber :=
  chamber_pathConnected.isConnected

end SignCompetition.Four
