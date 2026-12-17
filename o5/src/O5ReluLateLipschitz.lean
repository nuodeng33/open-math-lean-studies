module

public import O5ReluAnchoredGeometry

@[expose] public section

/-! A bounded almost-everywhere velocity gives a tail Lipschitz bound
without assuming one fixed face, using the verified finite-dimensional
arc-length inequality. -/
open Filter MeasureTheory Set InnerProductSpace
open scoped Topology Interval NNReal
namespace MAIS.O5ExponentialAngular
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem lipschitz_tail_of_ae_speed {z v : ℝ → E} {T M : ℝ} (hM : 0 ≤ M)
    (hLip : ∀ a b, T ≤ a → a ≤ b → ∃ K : ℝ≥0, LipschitzOnWith K z (Icc a b))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt z (v t) t ∧ ‖v t‖ ≤ M) :
    LipschitzOnWith ⟨M,hM⟩ z (Ici T) := by
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  have hme : Measurable (fun t => ‖deriv z t‖) := (measurable_deriv z).norm
  have hseg (a b : ℝ) (ha : T ≤ a) (hab : a ≤ b) : dist (z a) (z b) ≤ M*dist a b := by
    obtain ⟨K,hK⟩ := hLip a b ha hab
    have hdb : ∀ᵐ t : ℝ, t ∈ Ioo a b → HasDerivAt z (deriv z t) t :=
      hvel.mono (fun _ hh ht => (hh (ha.trans_lt ht.1)).1.differentiableAt.hasDerivAt)
    have hc : IntervalIntegrable (fun _ : ℝ => M) volume a b := intervalIntegrable_const
    have hD : (fun t => ‖deriv z t‖) ≤ᵐ[volume.restrict (Ioc a b)] fun _ => M := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hvel] with t ht ht'
      have hh := ht' (ha.trans_lt ht.1)
      change ‖deriv z t‖ ≤ M
      rw [hh.1.deriv]
      exact hh.2
    have hI : IntervalIntegrable (fun t => ‖deriv z t‖) volume a b := by
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
        (hc.1.mono' hme.aestronglyMeasurable ?_)
      filter_upwards [hD] with t ht
      simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg (deriv z t))] using ht
    have hD' : (fun t => ‖deriv z t‖) ≤ᵐ[volume.restrict (Icc a b)] fun _ => M := by
      rwa [restrict_Ioc_eq_restrict_Icc] at hD
    refine (integral_arc_length_of_ae_deriv hab hK hdb hI).trans
      ((intervalIntegral.integral_mono_ae_restrict hab hI hc hD').trans_eq ?_)
    rw [intervalIntegral.integral_const,smul_eq_mul,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hab)]
    ring
  apply LipschitzOnWith.of_dist_le_mul
  intro a ha b hb
  rcases le_total a b with h | h
  · exact hseg a b ha h
  · calc
      _ = dist (z b) (z a) := dist_comm _ _
      _ ≤ M*dist b a := hseg b a hb h
      _ = _ := congrArg (fun q : ℝ => M*q) (dist_comm _ _)

end
end MAIS.O5ExponentialAngular
