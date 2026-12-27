module

public import TR03.HardMeasure
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A ridge trace cannot be small without a large quadratic form after deletion. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Hard
open Matrix Finset
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

open MeasureTheory Gauss

scoped instance matrixSc (α β : Type) [Fintype α] [Fintype β] :
    SecondCountableTopology (Matrix α β ℝ) :=
  inferInstanceAs (SecondCountableTopology (α → β → ℝ))

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {δ : ℝ} {p : ℕ}

omit [DecidableEq κ] in
theorem continuous_ridge (hδ : 0 < δ) :
    Continuous fun Y : Matrix ι κ ℝ => ridge Y δ := by
  have hs : Continuous fun Y : Matrix ι κ ℝ => shifted Y δ :=
    continuous_const.add (continuous_id.matrix_mul continuous_id.matrix_transpose)
  simp only [ridge,Matrix.inv_def,Ring.inverse_eq_inv]
  exact (hs.matrix_det.inv₀ fun Y =>
    (shifted_pos Y hδ).det_pos.ne').smul hs.matrix_adjugate

theorem continuous_slack (hδ : 0 < δ) :
    Continuous fun Y : Matrix ι κ ℝ => slack Y δ :=
  continuous_const.sub
    ((continuous_id.matrix_transpose.matrix_mul (continuous_ridge hδ)).matrix_mul continuous_id)

theorem measurable_surge (hδ : 0 < δ) :
    MeasurableSet {z : Matrix β κ ℝ × Matrix α κ ℝ | surge δ p z.2 z.1} := by
  have hs := (continuous_slack (ι := β) (κ := κ) hδ).comp
    (continuous_fst (Y := Matrix α κ ℝ))
  exact ((isClosed_le hs.matrix_trace continuous_const).inter
    (isClosed_le continuous_const (((continuous_snd.matrix_mul hs).matrix_mul
      continuous_snd.matrix_transpose).matrix_trace))).measurableSet

theorem surge_bound (hδ : 0 < δ) (hc : Fintype.card α = p) (U : Matrix β κ ℝ) :
    (law α κ).real {W | surge δ p W U} ≤ Real.exp (-32 * (p:ℝ)^2) := by
  by_cases ht : (slack U δ).trace ≤ 3*p
  · have hM : 16 * ((1 : Sq α).trace * (slack U δ).trace) ≤ 256*(p:ℝ)^2 := by
      rw [trace_one,hc]
      linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) p),
        sq_nonneg (p:ℝ)]
    have h := trace_upper PosSemidef.one (by rw [sub_self]; exact PosSemidef.zero)
      (slack_psd U hδ) (slack_le U hδ) hM
    rw [show -32 * (p:ℝ)^2 = -(256 * (p:ℝ)^2) / 8 by ring]
    simpa only [surge,ht,true_and,Matrix.one_mul] using h
  simpa only [surge,ht,false_and,Set.ofPred_false,measureReal_empty] using
    (Real.exp_pos (-32 * (p:ℝ)^2)).le


omit [DecidableEq κ] in
theorem split (I : Finset ι) :
    MeasurePreserving (fun Y : Matrix ι κ ℝ => (rows Y I, rows Y Iᶜ))
      (law ι κ) ((law I κ).prod (law ↥Iᶜ κ)) := by
  simp only [rows_eq]
  exact Gauss.splitRows I

theorem delete_law (hδ : 0 < δ) (I : Finset ι) (hI : Iᶜ.card = p) :
    (law ι κ).real {Y | surge δ p (rows Y Iᶜ) (rows Y I)} ≤ Real.exp (-32 * (p:ℝ)^2) := by
  have hm := measurable_surge (β := ↥I) (α := ↥Iᶜ) (κ := κ) (p := p) hδ
  have he := (split (κ := κ) I).measureReal_preimage hm.nullMeasurableSet
  refine he.le.trans (prod_right_le hm (Real.exp_pos _).le fun U => ?_)
  exact surge_bound hδ ((Fintype.card_coe Iᶜ).trans hI) U

theorem small_ridge (w : Window (Fintype.card ι) (Fintype.card κ) p) :
    (law ι κ).real {Y | (ridge Y (scale (Fintype.card κ) p)).trace <
      cut (Fintype.card κ) p} ≤ 2 ^ Fintype.card ι * Real.exp (-32 * (p:ℝ)^2) := by
  let F := fun I : Finset ι => {Y : Matrix ι κ ℝ | Iᶜ.card = p ∧
    surge (scale (Fintype.card κ) p) p (rows Y Iᶜ) (rows Y I)}
  have hn : (2:ℝ) ^ Fintype.card ι = (Fintype.card (Finset ι) : ℝ) := by
    rw [Fintype.card_finset]; norm_cast
  rw [hn]
  apply union_le F (fun Y h => surge_witness Y w h)
  intro I
  by_cases hI : Iᶜ.card = p
  · simpa only [F,hI,true_and] using delete_law (κ := κ) w.scale_pos I hI
  simpa only [F,hI,false_and,Set.ofPred_false,measureReal_empty] using
    (Real.exp_pos (-32*(p:ℝ)^2)).le

end TR03.Hard
