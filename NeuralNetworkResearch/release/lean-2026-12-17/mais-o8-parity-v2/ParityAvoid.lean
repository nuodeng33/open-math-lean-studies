import ParityInstability
/-! Frozen-mask avoidance applies to the actual mixed full-batch iterates,
    not to a trajectory sampled from an approximate conditional law. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Chamber Finset Filter MeasureTheory
open scoped Topology
attribute [local instance] netHaar

theorem frozen_step (η : ℝ) (S : State) (M : Finset Site)
    (h : live L (u S) = M) :
    update L eps η S = Frozen.F η M S := by
  have hh : actual (x (L:=L)) S = Frozen.K M := by
    funext i
    rw [Subsingleton.elim i (0:Fin 1)]
    exact h
  rw [full_step,hh]
  rfl

attribute [local irreducible] live

theorem no_frozen_endpoint {η : ℝ} (he : 0 < η) :
    ∀ᵐ S : State ∂volume,
      ∀ U : Hidden, Tendsto (fun n => a (Z η n S)) atTop (𝓝 0) →
      Tendsto (fun n => u (Z η n S)) atTop (𝓝 U) →
      (∃ i : Site, 0 < g U i) →
      ¬ ∃ M, ∀ᶠ n in atTop, live L (u (Z η n S)) = M := by
  let X (n : ℕ) (S : State) := coords 1 (Z η n S)
  let μ : Measure (Flat 1) := (volume : Measure State).map (coords 1)
  have hx (n : ℕ) : AEMeasurable (X n) volume :=
    ((coords 1).continuous.measurable.comp (evolve_m 1 L eps η n)).aemeasurable
  have hac (n : ℕ) : volume.map (X n) ≪ μ := by
    have h := (coords 1).toHomeomorph.measurableEmbedding.absolutelyContinuous_map
      (mixed_ac L eps η (Measure.AbsolutelyContinuous.refl (volume : Measure State)) n)
    rw [Measure.map_map (coords 1).toHomeomorph.measurable (evolve_m 1 L eps η n)] at h
    exact h
  haveI : μ.IsAddHaarMeasure := (coords 1).isAddHaarMeasure_map _
  have h0 := Cone.avoid_countable μ (Frozen.flat η) hx hac
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with S hs
  rintro U ha hu ⟨i,hi⟩ ⟨M,hm⟩
  have hh : M.Nonempty := by
    obtain ⟨n,hn,hg⟩ := (hm.and ((g_limit hu i).eventually (lt_mem_nhds hi))).exists
    rw [← hn]
    refine ⟨i,?_⟩
    rw [mem_live]
    exact hg
  let W : State := fun _ => (0,U)
  have ht : Tendsto (fun n => Z η n S) atTop (𝓝 W) := by
    apply tendsto_pi_nhds.mpr
    intro j
    rw [Subsingleton.elim j (0:Fin 1)]
    exact ha.prodMk_nhds hu
  apply hs
  refine ⟨M,?_,coords 1 W,Frozen.unstable M he hh (show a W = 0 from rfl),
    ((coords 1).continuous.tendsto W).comp ht⟩
  filter_upwards [hm] with n hn
  simp only [X,Frozen.flat,ContinuousLinearEquiv.symm_apply_apply]
  exact congrArg (coords 1) (frozen_step η (Z η n S) M hn)

/-- Inputs still required for parity limits, now free of all mask
    recurrence, training tie, balance, and probe conditions. -/
def LimitInput (η : ℝ) : Prop :=
  ∀ᵐ S : State ∂volume, let Y := fun n => Z η n S;
    Reverses Y → Alternates Y ∧ Tendsto (fun n => a (Y n)) atTop (𝓝 0) ∧
      ∃ U, Tendsto (fun n => u (Y n)) atTop (𝓝 U) ∧ ∃ i : Site, 0 < g U i

theorem endpoint_of_limit {η : ℝ} (he : 0 < η) (h : LimitInput η) : EndpointInput η := by
  filter_upwards [h,no_frozen_endpoint he] with S hS hn
  intro Y hr
  obtain ⟨halt,ha,U,hu,hi⟩ := hS hr
  exact ⟨halt,ha,hn U ha hu hi,U,hu,hi⟩

end MAIS.CoinLine.Parity
