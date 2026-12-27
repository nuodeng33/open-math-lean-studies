module

public import TR03.HardEvent
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Uniform control of all coefficient choices conditional on the head. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Hard
open Matrix Finset
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

open MeasureTheory
variable {α : Type} [Fintype α] [DecidableEq α] {D : Sq α}
  {Y : Matrix ι κ ℝ} {p : ℕ}

theorem mixed_bound (hd : Weight D) (ht : 2^18 * (p:ℝ) ≤ D.trace)
    (w : Window (Fintype.card ι) (Fintype.card κ) p)
    (hy : (Y * Yᵀ).PosDef)
    (hs : cut (Fintype.card κ) p ≤ (ridge Y (scale (Fintype.card κ) p)).trace)
    (X : Matrix α κ ℝ) :
    (Gauss.law α κ).real {Z | poor D Y (Z * rowProj Y + X * (1-rowProj Y))} ≤
      Real.exp (-4*(p:ℝ)^2) := by
  let δ := scale (Fintype.card κ) p
  have hδ : 0 < δ := w.scale_pos
  have hp := w.pos
  obtain ⟨F,hf,hd',hf',ht',hw⟩ := clip hd (row_projection hy).compl X
  have hf₀ : 2^17 * (p:ℝ) ≤ F.trace := by
    rw [trace_sub,trace_one,row_trace hy] at ht'
    have hv : (Fintype.card κ : ℝ) ≤ (Fintype.card ι : ℝ) + p := by exact_mod_cast w.pad
    linarith only [hp,ht,ht',hv]
  have hn : (p:ℝ)/4096 ≤ (test Y δ).trace := by
    rw [test_trace hy hδ,← w.scale_cut]
    exact mul_le_mul_of_nonneg_left hs hδ.le
  have hm : 32 * (p:ℝ)^2 ≤ F.trace * (test Y δ).trace := by
    refine le_trans ?_ (mul_le_mul hf₀ hn (by positivity) hf.trace_nonneg)
    exact le_of_eq (by ring)
  have hb := Gauss.trace_lower hf hf' (test_psd hy hδ) (test_le hy hδ)
  refine (measureReal_mono (μ := Gauss.law α κ) (s₂ := {Z : Matrix α κ ℝ |
    (F * Z * test Y δ * Zᵀ).trace ≤ F.trace * (test Y δ).trace / 4}) ?_).trans
      (hb.trans (Real.exp_le_exp.mpr (by linarith only [hm])))
  intro Z hz
  have hu := poor_test (Z := Z) hf hd' hw hz w
  change (F * Z * test Y δ * Zᵀ).trace < 4*(p:ℝ)^2 at hu
  change (F * Z * test Y δ * Zᵀ).trace ≤ _
  linarith only [hu,hm,sq_nonneg (p:ℝ)]

theorem conditional_bound (hd : Weight D) (ht : 2^18 * (p:ℝ) ≤ D.trace)
    (w : Window (Fintype.card ι) (Fintype.card κ) p)
    (hs : cut (Fintype.card κ) p ≤ (ridge Y (scale (Fintype.card κ) p)).trace) :
    (Gauss.law α κ).real {Z | poor D Y Z} ≤ Real.exp (-4*(p:ℝ)^2) := by
  by_cases hy : (Y * Yᵀ).PosDef
  · have hm : MeasurableSet {Z : Matrix α κ ℝ | poor D Y Z} :=
      (open_poor (ι := ι) (κ := κ) D).measurableSet.preimage (f := fun Z => (Y,Z))
        (measurable_const.prodMk measurable_id)
    have hp := row_projection hy
    have he := Gauss.mix (ι := α) (rowProj Y) (1-rowProj Y) hp.symm hp.idem rfl
    rw [← he.measureReal_preimage hm.nullMeasurableSet]
    apply prod_left_le (hm.preimage he.measurable) (Real.exp_pos _).le
    exact mixed_bound hd ht w hy hs
  have hz : {Z : Matrix α κ ℝ | poor D Y Z} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h => hy (poor_full h)
  rw [hz,measureReal_empty]
  exact (Real.exp_pos _).le

end TR03.Hard
