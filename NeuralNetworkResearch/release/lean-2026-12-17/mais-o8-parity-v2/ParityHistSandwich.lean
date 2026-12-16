import ParityHistTransport
/-! Terminal-cell sandwich. In particular no transverse Jacobian,
inverse density, or equality of pushforwards is assumed from outside. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset
variable {ι : Type} {D : Dynamics ι} {n : ℕ} {r s : ℝ} {y : Plane}
  {w : Fin n → ι} {z : ListOf n}

open MeasureTheory
open scoped ENNReal
variable {C κ : ℝ} {E F : Set Base}

theorem term_measurable (L : Local D) (hk : 0 ≤ D.k) (c : InverseControl D C κ)
    (G : Cone D) (hm : MeasurableSet E) (he : E ⊆ clean D w r) :
    MeasurableSet (term D w r '' E) :=
  measurable_image_of_fderivWithin hm
    (fun _ hv => (forward_nonzero L hk c G (he hv)).1.hasFDerivAt.hasFDerivWithinAt)
    ((bij_term L hk w r).injOn.mono he)

theorem volume_as_weight (L : Local D) (hk : 0 ≤ D.k) (c : InverseControl D C κ)
    (G : Cone D) (hm : MeasurableSet E) (he : E ⊆ clean D w r) :
    volume E = ∫⁻ t in term D w r '' E, ENNReal.ofReal (density D w r t) ∂volume := by
  simpa only [setLIntegral_one,mul_one] using inverse_integration L hk c G hm he (fun _ => 1)

theorem term_bound (L : Local D) (hk : 0 ≤ D.k) (c : InverseControl D C κ)
    (G : Cone D) {r' T : ℝ} (hm : MeasurableSet E) (he : E ⊆ clean D w r)
    (hm' : MeasurableSet F) (hf : F ⊆ clean D w r')
    (hi : term D w r '' E ⊆ term D w r' '' F) (ht : 0 ≤ T)
    (hill : ∀ s y, EndData D r s y → EndData D r' s y →
        density D w r (s,y) ≤ T*density D w r' (s,y)) :
    volume E ≤ ENNReal.ofReal T * volume F := by
  rw [volume_as_weight L hk c G hm he,volume_as_weight L hk c G hm' hf,
      ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (lintegral_mono_set hi)
  apply setLIntegral_mono' (term_measurable L hk c G hm he)
  rintro ⟨s,y⟩ h
  have e := (bij_term L hk w r).mapsTo.image_subset (image_mono he h)
  have e' := (bij_term L hk w r').mapsTo.image_subset (image_mono hf (hi h))
  rw [← ENNReal.ofReal_mul ht]
  exact ENNReal.ofReal_le_ofReal (hill _ _ e e')

theorem ratioCost_nn (G : Cone D) (c : InverseControl D C κ) :
    0 ≤ ratioCost G C κ :=
  mul_nonneg (Real.exp_pos _).le (budget_nn G c)

theorem terminal_upper (L : Local D) (hk : 0 ≤ D.k) (c : InverseControl D C κ)
    (G : Cone D) (hr : 0 ≤ r)
    (hm : MeasurableSet E) (he : E ⊆ clean D w r)
    (hm' : MeasurableSet F) (hf : F ⊆ clean D w 0)
    (hi : term D w r '' E ⊆ term D w 0 '' F) :
    volume E ≤ ENNReal.ofReal (1+ratioCost G C κ*r) * volume F := by
  have hb := ratioCost_nn G c
  refine term_bound L hk c G hm he hm' hf hi (by positivity) ?_
  intro s y e _
  obtain ⟨_,hp,hc⟩ := compare_density L hk c G e w
  exact (div_le_iff₀ hp).mp (by linarith only [(abs_le.mp hc).2])

theorem terminal_lower (L : Local D) (hk : 0 ≤ D.k) (c : InverseControl D C κ)
    (G : Cone D) (hr : 0 ≤ r) (ht : ratioCost G C κ*r ≤ 1/2)
    (hm : MeasurableSet E) (he : E ⊆ clean D w r)
    (hm' : MeasurableSet F) (hf : F ⊆ clean D w 0)
    (hi : term D w 0 '' F ⊆ term D w r '' E) :
    volume F ≤ ENNReal.ofReal (1+2*(ratioCost G C κ*r)) * volume E := by
  have hb := ratioCost_nn G c
  refine term_bound L hk c G hm' hf hm he hi (by positivity) ?_
  intro s y _ e
  obtain ⟨_,hp,hc⟩ := compare_density L hk c G e w
  have hz : 0 ≤ ratioCost G C κ*r := mul_nonneg hb hr
  have hlow : 1-ratioCost G C κ*r ≤ density D w r (s,y)/density D w 0 (s,y) := by
    linarith only [(abs_le.mp hc).1]
  have hh : 1 ≤ (1 + 2*(ratioCost G C κ*r)) * (1-ratioCost G C κ*r) := by
    nlinarith only [mul_nonneg hz (show 0 ≤ 1 - 2*(ratioCost G C κ*r) by linarith only [ht])]
  exact (le_mul_of_one_le_left hp.le hh).trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hp).mp hlow) (by positivity))

end MAIS.CoinLine.Parity.History

