module

public import TenB.Count
public import BBoxes.Box0
public import BBoxes.Box1
public import BBoxes.Box3
public import BBoxes.Box5
public import BBoxes.Box7

/-! Ten ordered inverse images throughout the entire closed dyadic cube,
and at least ten regular real points on a nonempty open subset. -/
@[expose] public section
namespace MultiplicationBudget.TenB
open OrderedB BBoxes ReflectionB
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 48000
set_option Elab.async false

def centers : Five := ![Box0.theta,Box1.theta,Box3.theta,Box5.theta,Box7.theta]

lemma certificates (i : Fin 5) : Reaches (centers i) := by
  fin_cases i
  · exact Box0.reaches
  · exact Box1.reaches
  · exact Box3.reaches
  · exact Box5.reaches
  · exact Box7.reaches

lemma separate : Separated centers := by
  unfold Separated
  decide +kernel

theorem cube {y : Slots ℝ} (h : Near y) :
    ∃ f : Idx → Fiber y, Function.Injective f ∧
      ∀ i, |(f i).val 2 - Cubic32.scaled (marker centers i)| ≤ Cubic32.scaled radius :=
  ten centers certificates separate h

theorem ordinary_ten : ∃ U : Set (Slots ℝ), IsOpen U ∧ U.Nonempty ∧
      ∀ y ∈ U, Near y ∧ Ordinary y ∧ 10 ≤ Nat.card (Fiber y) :=
  open_ten centers certificates separate

theorem degree_ten : 10 ≤ N := lower_degree centers certificates separate

end
end MultiplicationBudget.TenB
