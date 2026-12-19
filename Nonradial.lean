module

public import Population

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace
namespace Dictionary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}

theorem replace_zero (j : Fin m) (hj : z j = 0) (w : Dir E) :
    fit (Function.update U j w) z = fit U z := by
  unfold fit
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i = j
  · simp [h, hj]
  rw [Function.update_of_ne h]

theorem remove_duplicate (hl : 0 < lam) {i j : Fin m} (hne : i ≠ j)
    (hu : U i = U j) (y : E) : ∃ z, Minimizes lam y U z ∧ z j = 0 := by
  obtain ⟨z,hz⟩ := min_exists hl y U
  let w : Code m := z + Pi.single j (-z j)
  have hw : 0 ≤ w := shift_nonneg hz.1 j (by simp)
  refine ⟨w + Pi.single i (z j), ⟨shift_nonneg hw i (add_nonneg (hw i) (hz.1 j)), ?_⟩, ?_⟩
  · rw [← hz.2]
    unfold cost w
    rw [fit_add, fit_add, fit_single, fit_single, mass_add, mass_add, mass_single, mass_single,
      hu, neg_smul, add_assoc, neg_add_cancel, add_zero, add_assoc, neg_add_cancel, add_zero]
  simp [w, Pi.single_apply, Ne.symm hne]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

theorem omit_ae (hl : 0 < lam) {j : Fin m} (hn : ¬ Required lam μ U j) :
    ∀ᵐ y ∂μ, ∃ z, Minimizes lam y U z ∧ z j = 0 := by
  let S := {y | ∀ z, Minimizes lam y U z → 0 < z j}
  have h : μ S = 0 := by
    by_contra h
    exact hn ⟨S, (required_open hl U j).measurableSet, pos_iff_ne_zero.mpr h, fun _ h => h⟩
  have h' : ∀ᵐ y ∂μ, y ∉ S := ae_iff.mpr (by simpa using h)
  filter_upwards [h'] with y hy
  change ¬ ∀ z, Minimizes lam y U z → 0 < z j at hy
  push Not at hy
  obtain ⟨z,hz,hne⟩ := hy
  exact ⟨z,hz,le_antisymm hne (hz.1 j)⟩

theorem replacement_ae (hl : 0 < lam) (hμ : Moment μ) (hu : Optimal lam μ U)
    {j : Fin m} (hn : ¬ Required lam μ U j) (w : Dir E) :
    ∀ᵐ y ∂μ, loss lam y (Function.update U j w) = loss lam y U := by
  let V := Function.update U j w
  have h : (fun y => loss lam y V) ≤ᵐ[μ] fun y => loss lam y U := by
    filter_upwards [omit_ae hl hn] with y hy
    obtain ⟨z,hz,hj⟩ := hy
    refine (loss_le hl hz.1).trans_eq ?_
    rw [← hz.2, cost, cost, replace_zero j hj w]
  exact (integral_eq_iff_of_ae_le (integrable_loss hl hμ V) (integrable_loss hl hμ U) h).mp
    (le_antisymm (integral_mono_ae (integrable_loss hl hμ V) (integrable_loss hl hμ U) h)
      (hu V))

theorem nonradial_required [FiniteDimensional ℝ E] (hl : 0 < lam) (hμ : Moment μ)
    (hu : Optimal lam μ U) (hn : benchmark lam μ < objective lam μ U) (j : Fin m) :
    Required lam μ U j := by
  by_contra hj
  letI : Nonempty (Dir E) := ⟨U j⟩
  let W := TopologicalSpace.denseSeq (Dir E)
  have hW : DenseRange W := TopologicalSpace.denseRange_denseSeq _
  have h : ∀ᵐ y ∂μ, ∀ n, loss lam y (Function.update U j (W n)) = loss lam y U :=
    ae_all_iff.mpr fun n => replacement_ae hl hμ hu hj _
  apply hn.ne
  apply (benchmark_eq_iff hl hμ).mpr
  filter_upwards [omit_ae hl hj, h] with y hy hw
  obtain ⟨z,hz,he⟩ := hy
  have hdir (w : Dir E) : ⟪y - fit U z, (w : E)⟫ ≤ lam := by
    refine hW.induction_on (p := fun u => ⟪y - fit U z, (u : E)⟫ ≤ lam) w
      (isClosed_le (continuous_const.inner continuous_subtype_val) continuous_const) (fun n => ?_)
    have hm : Minimizes lam y (Function.update U j (W n)) z := by
      refine ⟨hz.1, ?_⟩
      rw [hw n, ← hz.2, cost, cost, replace_zero j he]
    simpa [replace_zero j he] using (kkt hl hm).1 j
  apply (radial_iff hl).mp
  apply (radial_residual_iff hl hz).mpr
  by_contra! hbad
  have hr := hl.trans hbad
  have he' : direction (y - fit U z) ∈ Metric.sphere (0:E) 1 := by
    simpa [Metric.mem_sphere] using dir_norm hr
  exact hbad.not_ge ((dir_inner hr).symm.trans_le (hdir ⟨_,he'⟩))

theorem nonradial_activity [FiniteDimensional ℝ E] (hl : 0 < lam) (hμ : Moment μ)
    (hu : Optimal lam μ U) (hn : benchmark lam μ < objective lam μ U) :
    Function.Injective U ∧ ∀ j, Required lam μ U j := by
  have h := nonradial_required hl hμ hu hn
  refine ⟨fun i j he => ?_,h⟩
  by_contra hne
  obtain ⟨A,_,hp,hA⟩ := h j
  obtain ⟨y,hy⟩ := nonempty_of_measure_ne_zero hp.ne'
  obtain ⟨z,hz,hj⟩ := remove_duplicate hl hne he y
  exact (hA y hy z hz).ne' hj

end Dictionary
