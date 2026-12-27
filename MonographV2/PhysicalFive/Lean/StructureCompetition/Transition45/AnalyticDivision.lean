module

public import StructureCompetition.Transition45.DividedRadius

/-! A real analytic parameter-dependent divided difference valid also on the central hyperplane. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}
    {p : P} {z : P × ℝ} {f : P × ℝ → ℝ}
    {A : FormalMultilinearSeries ℝ (P × ℝ) ℝ}

theorem series_subtract (h : HasFPowerSeriesAt f A (p,0)) :
    ∀ᶠ z : P × ℝ in 𝓝 (p,0),
      f z-f (z.1,0) = z.2 * (divided A).sum (z-(p,0)) := by
  have h₁ : Tendsto (flatten P) (𝓝 (p,0)) (𝓝 (p,0)) :=
    (flatten P).continuous.continuousAt
  have h₂ : Tendsto (fun z : P × ℝ => z-(p,0)) (𝓝 (p,0)) (𝓝 (0 : P × ℝ)) := by
    simpa only [id_eq,sub_self] using ((continuousAt_id (x := ((p,0):P × ℝ))).tendsto.sub_const (p,0))
  have hq := ((divided A).hasFPowerSeriesOnBall (divided_radius h.radius_pos)).hasFPowerSeriesAt
  filter_upwards [h.eventually_hasSum_sub,h₁.eventually h.eventually_hasSum_sub,
    h₂.eventually hq.eventually_hasSum] with z hz ht hg
  have sub := (hasSum_nat_add_iff' 1).mpr (hz.sub ht)
  have he : (fun _ : Fin 0 => z-(p,0)) = (fun _ => flatten P z-(p,0)) :=
    funext fun i => Fin.elim0 i
  simp only [Finset.sum_range_one,he,sub_self,sub_zero] at sub
  rw [zero_add] at hg
  refine sub.unique ((hg.mul_left z.2).congr_fun ?_)
  intro n
  have eq := telescoping A n (z-(p,0))
  rw [map_sub,show flatten P (p,0) = (p,0) by rfl,Prod.snd_sub,sub_zero] at eq
  exact eq.symm

theorem analytic_division (h : AnalyticAt ℝ f (p,0)) :
    ∃ g : P × ℝ → ℝ, AnalyticAt ℝ g (p,0) ∧
      ∀ᶠ z in 𝓝 (p,(0:ℝ)), f z-f (z.1,0) = z.2 * g z := by
  obtain ⟨A,hA⟩ := h
  have hq := ((divided A).hasFPowerSeriesOnBall (divided_radius hA.radius_pos)).hasFPowerSeriesAt
  exact ⟨fun z => (divided A).sum (z-(p,0)),
    hq.analyticAt.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self _),
    series_subtract hA⟩

end
end StructureCompetition.Transition45
