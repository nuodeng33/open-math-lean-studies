import ParityExcision
import ParityTail

/-! §5. Compare the two tails to a fixed, *physical*, positive mass
    below the excision cutoff. Unlike a terminal-density lower bound,
    this estimate uses neither absolute continuity in s nor J > 0. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Original
open Mixed MeasureTheory Real Set Filter
open scoped Topology ENNReal

variable {η b c β : ℝ} {A : Set State}

theorem energy_nn (r : Row) : 0 ≤ energy r := by unfold energy;positivity

theorem mass_lower (hb : b ∈ Good η) :
    ∃ K : ℝ, 0 < K ∧ ∀ β : ℝ, 0 < β → K * exp (-β*b) ≤ mass (plus η) β := by
  let D := Sublevel η b
  let g : Row → ℝ := fun r => exp (-1*energy r)
  have hi : Integrable g (volume.restrict D) := (integrable_energy (t:= -1) (by norm_num)).restrict
  refine ⟨∫ r in D, g r,?_,?_⟩
  · rw [integral_pos_iff_support_of_nonneg (show 0 ≤ g from fun r => (exp_pos _).le) hi]
    have hs : Function.support g = Set.univ :=
      Set.eq_univ_of_forall fun r => (exp_pos (-1*energy r)).ne'
    rw [hs,Measure.restrict_apply_univ]
    exact hb
  intro β hβ
  have hj := integrable_energy (neg_neg_of_pos hβ)
  rw [←integral_mul_const]
  calc
    _ ≤ ∫ r in D, exp (-β*energy r) := by
      apply integral_mono_ae (hi.mul_const _) hj.restrict
      apply ae_restrict_of_forall_mem (sublevel_m η b)
      intro r hr
      change exp (-1*energy r) * exp (-β*b) ≤ _
      rw [← exp_add,exp_le_exp]
      nlinarith [energy_nn r,hr.2]
    _ ≤ mass (plus η) β := by
      apply setIntegral_mono_set hj.integrableOn (Eventually.of_forall (fun r => (exp_pos _).le))
      exact Eventually.of_forall fun r hr => hr.1

def tailConstant (c : ℝ) := exp c * (∫ r : Row, exp (-1 * energy r))

theorem minus_extra (hβ : 1 ≤ β) (ha : MeasurableSet A) (hs : A ⊆ minus η)
    (hc : ∀ᵐ S : State ∂volume, S ∈ minus η → energy (unpack S) < c → S ∈ A) :
    mass (minus η) β ≤ mass A β + tailConstant c * exp (-β*c) := by
  have hm : MeasurableSet (minus η) := (phase_m η 1).diff (phase_m η 0)
  have h1 : ∀ᵐ r ∂volume.restrict (unpack.symm ⁻¹' (minus η \ A)), c ≤ energy r := by
    apply (ae_restrict_iff' ((hm.diff ha).preimage unpack.symm.measurable)).mpr
    have hp : MeasurePreserving unpack.symm volume volume :=
      (volume_preserving_funUnique (Fin 1) Row).symm _
    filter_upwards [hp.quasiMeasurePreserving.ae hc] with r hr
    intro hd
    exact le_of_not_gt fun h => hd.2 (hr hd.1 (by rwa [unpack.apply_symm_apply]))
  have h2 := radial_tail hβ h1
  have hi := integrable_energy (show -β < 0 by linarith)
  calc
    _ = mass A β + mass (minus η \ A) β := by
      unfold mass
      rw [← setIntegral_union _ ((hm.diff ha).preimage unpack.symm.measurable)
        hi.integrableOn hi.integrableOn,←Set.preimage_union,union_diff_cancel hs]
      exact disjoint_left.mpr fun _ h1 h2 => h2.2 h1
    _ ≤ _ := add_le_add le_rfl h2

end MAIS.CoinLine.Parity.Original
