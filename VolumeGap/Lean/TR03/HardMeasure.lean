module

public import TR03.Gauss
public import TR03.HardWindow
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Elementary probability comparisons, including section bounds without selectors. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Hard
open Matrix Finset
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

open MeasureTheory
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {E : Set (α × β)} {c : ℝ}

theorem prod_right_le (hE : MeasurableSet E) (hc : 0 ≤ c)
    (h : ∀ a, ν.real {b | (a,b) ∈ E} ≤ c) : (μ.prod ν).real E ≤ c := by
  apply (ENNReal.ofReal_le_ofReal_iff hc).mp
  rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),Measure.prod_apply hE]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal c) ?_).trans (by simp)
  intro a
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using!
    ENNReal.ofReal_le_ofReal (h a)

theorem prod_left_le (hE : MeasurableSet E) (hc : 0 ≤ c)
    (h : ∀ b, μ.real {a | (a,b) ∈ E} ≤ c) : (μ.prod ν).real E ≤ c := by
  apply (ENNReal.ofReal_le_ofReal_iff hc).mp
  rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),Measure.prod_apply_symm hE]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal c) ?_).trans (by simp)
  intro b
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using!
    ENNReal.ofReal_le_ofReal (h b)

theorem prod_left_ge (hE : MeasurableSet E)
    (h : ∀ᵐ b ∂ν, c ≤ μ.real {a | (a,b) ∈ E}) : c ≤ (μ.prod ν).real E := by
  apply (ENNReal.ofReal_le_ofReal_iff measureReal_nonneg).mp
  rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),Measure.prod_apply_symm hE]
  refine le_trans (b := ∫⁻ _ : β, ENNReal.ofReal c ∂ν) (by simp) (lintegral_mono_ae ?_)
  filter_upwards [h] with b hb
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using!
    ENNReal.ofReal_le_ofReal hb

omit [DecidableEq ι] in
theorem union_le {G : Set α} (F : ι → Set α)
    (hG : ∀ x ∈ G, ∃ i, x ∈ F i) (hF : ∀ i, μ.real (F i) ≤ c) :
    μ.real G ≤ Fintype.card ι * c := by
  have hsub : G ⊆ ⋃ i, F i := fun x hx => Set.mem_iUnion.mpr (hG x hx)
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le F).trans ?_)
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s := univ) fun i _ => hF i

end TR03.Hard
