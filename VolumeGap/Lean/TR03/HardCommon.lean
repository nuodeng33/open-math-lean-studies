module

public import TR03.HardPrices
public import TR03.HardHaar
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! One orientation for every set of selected columns. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Hard
open Matrix Finset
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

open MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {l : ι → ℝ} {a b : ℝ} {H : Finset ι} {k p : ℕ}

theorem one_selector (hl : Positive l) (ha : 0 < a) (hb : 0 < b)
    (hH : ∀ i ∈ H, a ≤ l i) (hcost : (k:ℝ)*b ≤ a/4)
    (ht : 2^18 * (p:ℝ) ≤ ∑ i : ↥Hᶜ, min 1 (l i.val / b))
    (w : Window H.card k p) (I : Pick ι k) :
    (haar ι).real {V | err (gram l V⁻¹) I.val < k*b} ≤ Real.exp (-3*(k:ℝ)) := by
  let D := diagonal (prices l H b)
  have hm := (open_poor (ι := ↥H) (κ := Fin k) D).measurableSet
  have hv := split (κ := Fin k) H
  have hn : Window (Fintype.card ↥H) (Fintype.card (Fin k)) p := by
    rwa [Fintype.card_coe,Fintype.card_fin]
  have ht' : 2^18 * (p:ℝ) ≤ D.trace := by
    rw [show D = diagonal (prices l H b) from rfl,trace_diagonal]
    exact ht
  have hu := probability (price_weight hl H hb) ht' hn
  rw [Fintype.card_fin] at hu
  refine le_trans ?_ ((hv.measureReal_preimage hm.nullMeasurableSet).le.trans hu)
  have hB : MeasurableSet {W | err (gram l W) I.val < k*b} :=
    (isOpen_lt (continuous_errors hl I.val) continuous_const).measurableSet
  refine transfer I.val ((Fintype.card_fin k).trans I.property.symm)
    (hm.preimage hv.measurable) hB ?_
  intro V hV G T he
  exact read_poor hl ha hb hH (by rw [Fintype.card_fin];exact hcost)
    I.val V (by rw [Fintype.card_fin];exact hV) G T he

theorem simultaneous (hl : Positive l) (h : Fintype.card ι = 2*k)
    (ha : 0 < a) (hb : 0 < b)
    (hH : ∀ i ∈ H, a ≤ l i) (hcost : (k:ℝ)*b ≤ a/4)
    (ht : 2^18 * (p:ℝ) ≤ ∑ i : ↥Hᶜ, min 1 (l i.val / b))
    (w : Window H.card k p) : k*b ≤ x k l := by
  rw [le_x_iff hl (by omega)]
  by_contra! hbad
  let E := fun I : Pick ι k => {V : Ortho ι | err (gram l V⁻¹) I.val < k*b}
  have hu := union_le (μ := haar ι) (G := Set.univ) E (fun V _ => hbad V⁻¹)
    (one_selector hl ha hb hH hcost ht w)
  have hi : Fintype.card (Pick ι k) ≤ 2 ^ (2*k) := by
    rw [← h,← Fintype.card_finset]
    exact Fintype.card_le_of_injective _ Subtype.val_injective
  have hj : (Fintype.card (Pick ι k) : ℝ) ≤ (2 : ℝ) ^ (2*k) := by exact_mod_cast hi
  have hv := hu.trans_lt ((mul_le_mul_of_nonneg_right hj (Real.exp_pos _).le).trans_lt
    (affordable w.size))
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,lt_self_iff_false] at hv

end TR03.Hard
