module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.Star.Unitary

public import TR03.HardProbability
public import TR03.HardSpan
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Haar transfer from a single Gaussian column sample without a measurable basis choice. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Hard
open Matrix Finset
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

open MeasureTheory
open scoped Matrix.Norms.L2Operator

def allOrthogonal (ι : Type) [Fintype ι] [DecidableEq ι] :
    TopologicalSpace.PositiveCompacts (Ortho ι) :=
  ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩

def haar (ι : Type) [Fintype ι] [DecidableEq ι] : Measure (Ortho ι) :=
  Measure.haarMeasure (allOrthogonal ι)

instance probabilityHaar : IsProbabilityMeasure (haar ι) :=
  ⟨Measure.haarMeasure_self (K₀ := allOrthogonal ι)⟩

theorem invariant (W : Ortho ι) :
    MeasurePreserving (fun V : Ortho ι => W * V) (haar ι) (haar ι) := by
  unfold haar
  exact measurePreserving_mul_left _ W

def turn (x : Ortho ι × Matrix ι κ ℝ) : Matrix ι κ ℝ := (x.1⁻¹).val * x.2

omit [DecidableEq κ] [Fintype κ] in
theorem continuous_turn : Continuous (turn (ι := ι) (κ := κ)) :=
  (continuous_subtypeVal.comp continuous_fst.inv).matrix_mul continuous_snd

omit [DecidableEq κ] in
theorem turn_prob {E : Set (Matrix ι κ ℝ)} (hE : MeasurableSet E) :
    ((haar ι).prod (Gauss.law ι κ)).real (turn ⁻¹' E) ≤ (Gauss.law ι κ).real E := by
  apply prod_right_le (hE.preimage continuous_turn.measurable) measureReal_nonneg
  intro V
  exact ((Gauss.left V⁻¹).measureReal_preimage hE.nullMeasurableSet).le

theorem transfer (I : Finset ι) (hc : Fintype.card κ = I.card)
    {E : Set (Matrix ι κ ℝ)} (hE : MeasurableSet E)
    {B : Set (Ortho ι)} (hB : MeasurableSet B)
    (hs : ∀ W ∈ B, ∀ (G : Matrix ι κ ℝ) (T : Matrix κ I ℝ),
      G * T = W.val * inc I → G ∈ E) :
    (haar ι).real {V | V⁻¹ ∈ B} ≤ (Gauss.law ι κ).real E := by
  refine le_trans ?_ (turn_prob hE)
  apply prod_left_ge (hE.preimage continuous_turn.measurable)
  filter_upwards [Gauss.injective_ae (hc.le.trans (card_le_univ I))] with G hG
  obtain ⟨W,T,he⟩ := orient hG I hc
  have hm : MeasurableSet {V | V⁻¹ ∈ B} := hB.preimage measurable_inv
  rw [← (invariant W⁻¹).measureReal_preimage hm.nullMeasurableSet]
  refine measureReal_mono ?_
  intro V hV
  change (W⁻¹ * V)⁻¹ ∈ B at hV
  rw [_root_.mul_inv_rev,inv_inv] at hV
  change (V⁻¹).val * G ∈ E
  apply hs _ hV _ T
  rw [Matrix.mul_assoc,he,← Matrix.mul_assoc]
  rfl

end TR03.Hard
