import Batteries.Tactic.OpenPrivate
import O5ReluGeneralPrefixMode
import O5ReluDescentBridge
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! Close the guarded finite descent in the original exponential ReLU
branch. Every appended parameter coefficient is certified on all late
actual occupied faces. The finite measure counts original operator
rates still below the last retained rate. -/
open Filter MeasureTheory Set Finset InnerProductSpace
open scoped Topology NNReal
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFaceOperator MAIS.SelectionUniformFace
open MAIS.SelectionEnergy MAIS.SelectionNonzeroLimit MAIS.SelectionFaceTaylor
open MAIS.O5Exponential MAIS.SelectionFiniteDescent
open private MAIS.O5Exponential.evaluate_eq_univ from O5ReluDescentBridge
open private MAIS.SelectionFiniteDescent.PartialExpansion.lastRate_append from MAISSelectionFiniteDescent
open private MAIS.O5ExponentialAngular.parameterUnpack_apply from O5ReluPhysicalPackedFlow
namespace MAIS.O5ExponentialAngular
noncomputable section
variable {I G : Type} [Group G] [Fintype G] [Fintype I]

private def physicalSpectrum (rate : ℝ) : Finset ℝ := by
  classical
  exact (Finset.univ : Finset (FaceIndex I G)).biUnion (fun f =>
    (Module.End.finite_spectrum (physicalAmbientGenerator rate f).toLinearMap).toFinset)

private theorem eigen_rate_mem_physicalSpectrum (rate nu : ℝ) (f : FaceIndex I G)
    (w : ParameterSpace I G) (hw : w ≠ 0)
    (h : physicalAmbientGenerator rate f w = nu • w) :
    nu ∈ physicalSpectrum (I := I) (G := G) rate := by
  classical
  unfold physicalSpectrum
  apply Finset.mem_biUnion.mpr
  refine ⟨f,Finset.mem_univ _, ?_⟩
  have he : Module.End.HasEigenvector (physicalAmbientGenerator rate f).toLinearMap nu w :=
    ⟨Module.End.mem_eigenspace_iff.mpr h,hw⟩
  simpa only [Set.Finite.mem_toFinset] using (Module.End.hasEigenvalue_of_hasEigenvector he).mem_spectrum

private theorem eventually_eigen_rate_mem (rate nu S : ℝ) (p : ℝ → Params I G)
    (w : ParameterSpace I G) (hw : w ≠ 0)
    (h : ∀ᵐ t : ℝ, S < t → physicalAmbientGenerator rate (physicalIndex (p t)) w = nu • w) :
    nu ∈ physicalSpectrum (I := I) (G := G) rate := by
  haveI : (ae (volume.restrict (Ioi S))).NeBot := ae_restrict_neBot.mpr
    (by rw [Real.volume_Ioi]; exact ENNReal.top_ne_zero)
  have he : ∀ᵐ t ∂volume.restrict (Ioi S), physicalAmbientGenerator rate (physicalIndex (p t)) w = nu • w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae h] with t ht h'
    exact h' ht
  obtain ⟨t,ht⟩ := he.exists
  exact eigen_rate_mem_physicalSpectrum rate nu _ w hw ht

private def physicalPrefixGood (rate T : ℝ) (p : ℝ → Params I G)
    (q : PartialExpansion (parameterUnpack ∘ p)) : Prop :=
  lastRate q.modes ≤ 0 ∧
  (∀ m ∈ q.modes, lastRate q.modes ≤ m.1 ∧ m.1 < 0) ∧
  ∃ V ≥ T, ∀ᵐ t : ℝ, V < t → ∀ m ∈ q.modes,
    physicalAmbientGenerator rate (physicalIndex (p t)) m.2 = m.1 • m.2

private theorem modeSum_continuous_or_lip {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset X) (r : X → ℝ) (m : X → E) :
    Continuous (modeSum S r m) ∧ ∀ a b : ℝ, ∃ L : ℝ≥0,
      LipschitzOnWith L (modeSum S r m) (Icc a b) := by
  have hC (v : X → E) : Continuous (modeSum S r v) := by
    unfold modeSum
    apply continuous_finsetSum
    intro i _
    fun_prop
  refine ⟨hC m,fun a b => ?_⟩
  let d := modeSum S r (fun i => r i • m i)
  obtain ⟨B,hB⟩ := (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn
    (hC (fun i => r i • m i)).continuousOn
  let K : ℝ≥0 := ⟨max B 0,le_max_right _ _⟩
  refine ⟨K,(convex_Icc a b).lipschitzOnWith_of_nnnorm_deriv_le
    (fun t _ => (hasDerivAt_modeSum_exact S r m t).differentiableAt) ?_⟩
  intro t ht
  rw [(hasDerivAt_modeSum_exact S r m t).deriv]
  exact (hB t ht).trans (le_max_left _ _)

set_option maxHeartbeats 1800000 in
theorem physical_centered_output_exponential_terminal
    (rate T b C₁ : ℝ) (p v : ℝ → Params I G) (hb : 0 < b) (hC₁ : 0 ≤ C₁)
    (hp : Tendsto p atTop (𝓝 0))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt p (v t) t)
    (hcl : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (p t))
    (hdecay : ∀ᶠ t in atTop, ‖parameterUnpack (p t)‖ ≤ C₁*Real.exp (-b*t))
    (hcont : ContinuousOn (parameterUnpack ∘ p) (Ici T))
    (hLip : ∀ a z, T ≤ a → a ≤ z → ∃ L : ℝ≥0,
      LipschitzOnWith L (parameterUnpack ∘ p) (Icc a z)) :
    (∀ᶠ t in atTop, centeredLogits (p t) = 0) ∨
    ∃ mu : ℝ, ∃ L : Tensor G, L ≠ 0 ∧
      Tendsto (fun t => Real.exp (-mu*t) • centeredLogits (p t)) atTop (𝓝 L) := by
  classical
  let θ := parameterUnpack ∘ p
  let Sigma := physicalSpectrum (I := I) (G := G) rate
  let Goal := (∀ᶠ t in atTop, centeredLogits (p t) = 0) ∨
    ∃ mu : ℝ, ∃ L : Tensor G, L ≠ 0 ∧
      Tendsto (fun t => Real.exp (-mu*t) • centeredLogits (p t)) atTop (𝓝 L)
  have hθ0 : Tendsto θ atTop (𝓝 0) := by
    simpa only [map_zero] using (parameterUnpack.continuous.tendsto (0:Params I G)).comp hp
  have hRec (q : PartialExpansion θ) : physicalPrefixGood rate T p q → Goal := by
    refine (measure (remaining (θ := θ) Sigma)).wf.induction
      (C := fun q => physicalPrefixGood rate T p q → Goal) q ?_
    intro q ih hGood
    obtain ⟨hLast,hRates,V,hV,hOcc⟩ := hGood
    let D := Fin q.modes.length
    let S : Finset D := univ
    let r (i : D) := (q.modes.get i).1
    let a (i : D) := (q.modes.get i).2
    let c (i : D) := parameterTables (a i)
    let P := modeSum S r c
    let y := p-P
    have hRel (t : ℝ) : p t = modeSum S r c t+y t := by
      change p t = P t+(p t-P t)
      abel
    have hA (i : D) : parameterUnpack (c i) = a i := by
      change parameterEquiv.symm (parameterEquiv (a i)) = a i
      exact ContinuousLinearEquiv.symm_apply_apply _ _
    have hPack (t : ℝ) : parameterUnpack (P t) = q.approximation t := by
      change parameterUnpack (modeSum S r c t) = evaluate q.modes t
      rw [modeSum_map,MAIS.O5Exponential.evaluate_eq_univ]
      unfold modeSum
      apply sum_congr rfl
      intro i hi
      exact congrArg (fun z : ParameterSpace I G => Real.exp (r i*t) • z) (hA i)
    have hY (t : ℝ) : parameterUnpack (y t) = q.residual t := by
      change parameterUnpack (p t-P t) = θ t-q.approximation t
      rw [map_sub,hPack]
      rfl
    have hP (t : ℝ) : parameterTables (q.residual t) = y t := by
      rw [← hY]
      exact ContinuousLinearEquiv.apply_symm_apply parameterEquiv (y t)
    have hsmall : Tendsto (rescale (lastRate q.modes) q.residual) atTop (𝓝 0) := q.small
    have hy : Tendsto (fun t => Real.exp (-(lastRate q.modes)*t) • y t) atTop (𝓝 0) := by
      have h := ((parameterTables : ParameterSpace I G →L[ℝ] Params I G).continuous.tendsto 0).comp hsmall
      rw [map_zero] at h
      apply h.congr
      intro t
      simp only [Function.comp_apply,rescale,map_smul,hP]
    have hr (i : D) (_ : i ∈ S) : lastRate q.modes ≤ r i := (hRates _ (List.get_mem q.modes i)).1
    have hn (i : D) (_ : i ∈ S) : r i < 0 := (hRates _ (List.get_mem q.modes i)).2
    have hpP : Tendsto P atTop (𝓝 0) := tendsto_modeSum_zero S r c hn
    have hy0 : Tendsto y atTop (𝓝 0) := by
      have H : Tendsto (fun t => p t - P t) atTop (𝓝 0) := by
        simpa only [sub_zero] using hp.sub hpP
      exact H.congr (fun _ => rfl)
    have hPc (t : ℝ) : parameterUnpack (P t) = modeSum S r a t := by
      rw [hPack,PartialExpansion.approximation,MAIS.O5Exponential.evaluate_eq_univ]
    obtain ⟨hCP,hLP⟩ := modeSum_continuous_or_lip S r a
    have hcY : ContinuousOn (parameterUnpack ∘ y) (Ici V) := by
      have hEq : (parameterUnpack ∘ y) = θ-modeSum S r a := by
        funext t
        change parameterUnpack (p t-P t) = parameterUnpack (p t)-modeSum S r a t
        rw [map_sub,hPc]
      rw [hEq]
      exact (hcont.mono (fun _ ht => hV.trans ht)).sub hCP.continuousOn
    have hLY (a₀ b₀ : ℝ) (ha : V ≤ a₀) (hab : a₀ ≤ b₀) :
        ∃ L : ℝ≥0, LipschitzOnWith L (parameterUnpack ∘ y) (Icc a₀ b₀) := by
      have hEq : (parameterUnpack ∘ y) = θ-modeSum S r a := by
        funext t
        change parameterUnpack (p t-P t) = parameterUnpack (p t)-modeSum S r a t
        rw [map_sub,hPc]
      rw [hEq]
      obtain ⟨A,hA⟩ := hLip a₀ b₀ (hV.trans ha) hab
      obtain ⟨B,hB⟩ := hLP a₀ b₀
      exact ⟨A+B,hA.sub hB⟩
    have hPfx : ∀ᵐ t : ℝ, V < t → ∀ i ∈ S,
        physicalAmbientGenerator rate (physicalIndex (p t)) (parameterUnpack (c i)) =
          r i • parameterUnpack (c i) := by
      filter_upwards [hOcc] with t ht hT i hi
      rw [hA i]
      exact ht hT _ (List.get_mem q.modes i)
    have hstep := physical_prefix_terminal_or_next_eigenmode rate V (lastRate q.modes) b C₁
      p v y S r c hRel hr hn hb hC₁ hy hy0
      (hvel.mono fun _ ht hT => ht (hV.trans_lt hT))
      (hcl.mono fun _ ht hT => ht (hV.trans_lt hT))
      hp hdecay hcY hLY hPfx
    rcases hstep with hz | hEnd | ⟨nu,w,hw,hwLim,U,hU,hE⟩
    · exact Or.inl hz
    · exact Or.inr hEnd
    have hlead : Tendsto (rescale nu q.residual) atTop (𝓝 w) := by
      exact hwLim.congr (fun t => by rw [rescale, hY])
    have hlt := rate_lt_of_rescaled_limits q.small hlead hw
    have hneg : nu < 0 := hlt.trans_le hLast
    let q' := q.append nu w hlead
    have hmem : nu ∈ Sigma := eventually_eigen_rate_mem rate nu U p w hw hE
    have hExt : Extracts Sigma q q' := ⟨nu,hmem,w,hw,hlead,rfl⟩
    apply ih q' (remaining_decreases hExt)
    refine ⟨?_,?_,U,hV.trans hU,?_⟩
    · change lastRate (q.modes++[(nu,w)]) ≤ 0
      rw [MAIS.SelectionFiniteDescent.PartialExpansion.lastRate_append]
      exact hneg.le
    · intro m hm
      change m ∈ q.modes++[(nu,w)] at hm
      change lastRate (q.modes++[(nu,w)]) ≤ m.1 ∧ m.1 < 0
      rw [MAIS.SelectionFiniteDescent.PartialExpansion.lastRate_append]
      rcases List.mem_append.mp hm with hm | hm
      · exact ⟨hlt.le.trans (hRates m hm).1,(hRates m hm).2⟩
      · rcases List.mem_singleton.mp hm
        exact ⟨le_rfl,hneg⟩
    · filter_upwards [hOcc,hE] with t ht ht' htU m hm
      change m ∈ q.modes++[(nu,w)] at hm
      rcases List.mem_append.mp hm with hm | hm
      · exact ht (hU.trans_lt htU) m hm
      · rcases List.mem_singleton.mp hm
        exact ht' htU
  apply hRec (PartialExpansion.start hθ0)
  refine ⟨by rfl,?_,T,le_rfl,?_⟩
  · intro m hm
    exact (List.not_mem_nil hm).elim
  · exact .of_forall (fun _ _ m hm => (List.not_mem_nil hm).elim)

#print axioms physical_centered_output_exponential_terminal
end
end MAIS.O5ExponentialAngular
