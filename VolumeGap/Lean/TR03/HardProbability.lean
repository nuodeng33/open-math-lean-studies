module

public import TR03.HardConditional
public import TR03.HardExponents
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A uniform exponentially small upper bound for the open event. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Hard
open Matrix Finset
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

open MeasureTheory
variable {α : Type} [Fintype α] [DecidableEq α] {D : Sq α} {p : ℕ}

theorem probability (hd : Weight D) (ht : 2^18 * (p:ℝ) ≤ D.trace)
    (w : Window (Fintype.card ι) (Fintype.card κ) p) :
    ((Gauss.law ι κ).prod (Gauss.law α κ)).real {z | poor D z.1 z.2} ≤
      Real.exp (-3*(Fintype.card κ:ℝ)) := by
  let μ := Gauss.law ι κ
  let ν := Gauss.law α κ
  let E := {z : Matrix ι κ ℝ × Matrix α κ ℝ | poor D z.1 z.2}
  let A := {Y : Matrix ι κ ℝ | (ridge Y (scale (Fintype.card κ) p)).trace <
      cut (Fintype.card κ) p}
  let T := A ×ˢ (Set.univ : Set (Matrix α κ ℝ))
  have hA : MeasurableSet A :=
    (isOpen_lt (continuous_ridge w.scale_pos).matrix_trace continuous_const).measurableSet
  have hB : MeasurableSet (E \ T) :=
    (open_poor D).measurableSet.diff (hA.prod MeasurableSet.univ)
  have hsmall : (μ.prod ν).real T ≤
      2 ^ Fintype.card ι * Real.exp (-32 * (p:ℝ)^2) := by
    unfold T
    rw [measureReal_prod_prod]
    simpa only [measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] using small_ridge w
  have hbig : (μ.prod ν).real (E \ T) ≤ Real.exp (-4*(p:ℝ)^2) := by
    apply prod_right_le hB (Real.exp_pos _).le
    intro Y
    by_cases hy : Y ∈ A
    · have hz : {Z | (Y,Z) ∈ E \ T} = (∅ : Set (Matrix α κ ℝ)) :=
        Set.eq_empty_of_forall_notMem fun Z hz => hz.2 ⟨hy,Set.mem_univ _⟩
      rw [hz,measureReal_empty]; exact (Real.exp_pos _).le
    have hh : {Z | (Y,Z) ∈ E \ T} ⊆ {Z | poor D Y Z} := fun _ hz => hz.1
    exact (measureReal_mono hh).trans (conditional_bound hd ht w (le_of_not_gt hy))
  have hsub : E ⊆ T ∪ (E \ T) := by
    intro z hz
    by_cases h : z ∈ T
    · exact Or.inl h
    exact Or.inr ⟨hz,h⟩
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add hsmall hbig).trans (cost_bound w)))

end TR03.Hard
