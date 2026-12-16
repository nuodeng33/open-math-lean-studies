import ParityChartScale
/-! # Unit Jacobian change of positive chart coordinates in the actual hidden row -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter
open scoped Topology ENNReal
open MAIS.CoinLine.Parity

abbrev E3 := EuclideanSpace ℝ (Fin 3)
def triplePi : Hidden3 ≃ᵐ (Fin 3 → ℝ) :=
  ((MeasurableEquiv.refl ℝ).prodCongr (@MeasurableEquiv.finTwoArrow ℝ _).symm).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm

theorem triplePi_mp : MeasurePreserving triplePi volume volume := by
  exact (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm.comp
    ((MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ).symm)

def hiddenE : Hidden3 ≃ᵐ E3 :=
  triplePi.trans (EuclideanSpace.measurableEquiv (Fin 3)).symm

theorem hiddenE_mp : MeasurePreserving hiddenE volume volume :=
  (EuclideanSpace.volume_preserving_measurableEquiv (Fin 3)).symm.comp triplePi_mp

theorem hiddenE_apply (u : Hidden3) : (fun i => hiddenE u i) = ![u.1,u.2.1,u.2.2] := by
  funext i
  fin_cases i <;> rfl

theorem hiddenE_add (u v : Hidden3) : hiddenE (u+v) = hiddenE u + hiddenE v := by
  ext i
  change (fun i => hiddenE (u+v) i) i = (fun i => hiddenE u i) i + (fun i => hiddenE v i) i
  rw [hiddenE_apply,hiddenE_apply,hiddenE_apply]
  fin_cases i <;> rfl

theorem hiddenE_smul (a : ℝ) (u : Hidden3) : hiddenE (a • u) = a • hiddenE u := by
  ext i
  change (fun i => hiddenE (a • u) i) i = a * (fun i => hiddenE u i) i
  rw [hiddenE_apply,hiddenE_apply]
  fin_cases i <;> rfl

theorem hiddenE_norm_sq (u : Hidden3) :
    ‖hiddenE u‖^2 = u.1^2 + (u.2.1^2 + u.2.2^2) := by
  rw [EuclideanSpace.norm_sq_eq]
  change (∑ i : Fin 3, ‖(fun i => hiddenE u i) i‖^2) = _
  rw [hiddenE_apply]
  simp [Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]

def rot (b : OrthonormalBasis (Fin 3) ℝ E3) : Box ≃ᵐ Box :=
  (MeasurableEquiv.refl ℝ).prodCongr
    (hiddenE.trans (b.measurableEquiv.symm.trans hiddenE.symm))

theorem rot_mp (b : OrthonormalBasis (Fin 3) ℝ E3) : MeasurePreserving (rot b) volume volume :=
  (MeasurePreserving.id (volume : Measure ℝ)).prod
    ((hiddenE_mp.symm.comp b.measurePreserving_measurableEquiv.symm).comp hiddenE_mp)

theorem rot_scale_jacobian {c h : ℝ} (hc : 0 < c) (hh : 0 < h)
    (b : OrthonormalBasis (Fin 3) ℝ E3) {E : Set Box} (hE : E ⊆ positive) (hEm : MeasurableSet E)
    {G : Box → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ x in ((rot b ∘ scale c h) '' E), G x) =
      ∫⁻ x in E, ENNReal.ofReal (jac c h x.1) * G ((rot b ∘ scale c h) x) := by
  rw [Set.image_comp]
  have hU := scale_event_m hc hh hE hEm
  have hv : MeasurableSet (rot b '' (scale c h '' E)) := (rot b).measurableSet_image.mpr hU
  rw [←lintegral_indicator hv,
    ←MeasurePreserving.lintegral_comp_emb (rot_mp b) (rot b).measurableEmbedding]
  have hind (x : Box) : (rot b '' (scale c h '' E)).indicator G (rot b x) =
      (scale c h '' E).indicator (G ∘ rot b) x := by
    by_cases hx : x ∈ scale c h '' E
    · rw [Set.indicator_of_mem (Set.mem_image_of_mem _ hx),Set.indicator_of_mem hx]
      rfl
    · have hy : rot b x ∉ rot b '' (scale c h '' E) := by
        rintro ⟨y,hy,he⟩
        exact hx ((rot b).injective he ▸ hy)
      rw [Set.indicator_of_notMem hy,Set.indicator_of_notMem hx]
  simp only [Function.comp_def, hind]
  rw [lintegral_indicator hU]
  exact radial_jacobian hc hh hE hEm (hG.comp (rot b).measurable)

#print axioms rot_scale_jacobian


end MAIS.CoinLine.ParityChart
