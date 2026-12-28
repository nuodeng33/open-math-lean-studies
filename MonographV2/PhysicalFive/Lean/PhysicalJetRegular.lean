import PhysicalJetBase

/-! The regular sheets, including the symmetric chart, on the same 4-plane
of target rays as the mixed folds. -/
namespace MF25.Crossing44.Reconstructed
open StructureCompetition Physical45 Physical45.CompensationRoots Transition45
open Physical45.CompensationRoots.BoxCheck.Four
open MF25.RayJet MF25.NILWitness Filter Topology Set
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 1000000
variable {z : Roots} {k : Site → Marks45.Chart} {J : Site → Active →L[ℝ] Marks45.Chart}
    {y : Center} {L : Fin 3 → Active →L[ℝ] ℝ} {W S : Params → Transition45.Shape}
    {b : Family Marks45.Chart} {u : Site → Set Marks45.Chart} {ρ : ℝ}
    {σ : Signs} {v : Transition45.Shape}

theorem aug_at_zero {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : X → Y) (x : X) (σ : X →L[ℝ] ℝ) :
    aug F x 0 σ = fderiv ℝ F x := by
  apply ContinuousLinearMap.ext
  intro v
  simp [aug_apply,quad]

theorem regular_pi (z : Roots) (i : Fin 3) : piCLM (sites z (ordinary i)) ≠ 0 := by
  change finitePos z (MF25.FinitePair.left i) *
    finitePos z (MF25.FinitePair.right i) ≠ 0
  exact mul_ne_zero (finite_nonzero _ _) (finite_nonzero _ _)

theorem RayInputs.regular_derivative (a : RayInputs z k J) (r : AtRoot z)
    (g : Germs y (actualW z) (sites z) L W b u S ρ)
    (i : Fin 3 ⊕ Unit) (v : Transition45.Shape) :
    HasDerivAt (b (.inl i) () ∘ inputRay (actualW z) v) (J (.inl i) (kick v)) 0 := by
  let j : Site := .inl i
  let q := inputRay (actualW z) v
  let B := b (.inl i) () ∘ q
  obtain ⟨ab,br⟩ := g.data.regular i
  have aq := inputRay_analytic (actualW z) v
  have q0 := inputRay_zero (actualW z) v
  have az : AnalyticAt ℝ B 0 := ab.comp_of_eq aq q0
  have c : B 0 = sites z j := (congrArg _ q0).trans br.start
  have ht : Tendsto q (𝓝 0) (𝓝 (rootParams (actualW z))) := q0 ▸ aq.continuousAt.tendsto
  have curve : Marks45.model 0 ∘ B =ᶠ[𝓝 (0:ℝ)]
      fun t => Marks45.model 0 (sites z j) + t • kick v := by
    filter_upwards [ht.eventually br.solves] with t he
    exact inputRay_model r j he
  have df := (fixed_model_analytic (sites z j)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    0 az.differentiableAt.hasDerivAt c.symm
  have d : HasDerivAt (fun t : ℝ => Marks45.model 0 (sites z j) + t • kick v) (kick v) 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const (kick v)).const_add
      (Marks45.model 0 (sites z j))
  have e := df.unique (d.congr_of_eventuallyEq curve)
  have inv := a.inv (.inl i)
  rw [a.zero,aug_at_zero] at inv
  have dy : deriv B 0 = J j (kick v) := by rw [← e]; exact (inv _).symm
  exact dy ▸ az.differentiableAt.hasDerivAt

theorem RayInputs.regular_ray (a : RayInputs z k J) (r : AtRoot z)
    (g : Germs y (actualW z) (sites z) L W b u S ρ)
    (ok : jetGood z k J v) (i : Fin 3 ⊕ Unit) :
    let q := inputRay (actualW z) v
    Tendsto (fun t : ℝ => t⁻¹ • (Shp y (q t,b (.inl i) () (q t)) - ![-1,1,0,-1]))
      (𝓝[>] 0) (𝓝 (jetSpeed z k J (.inl i) v)) ∧
    (∀ᶠ t in 𝓝[>] (0:ℝ), positionProduct (q t,b (.inl i) () (q t)) ≠ 0) := by
  let q := inputRay (actualW z) v
  let B := b (.inl i) () ∘ q
  have d := a.regular_derivative r g i v
  have h := g.data.regular i
  have c : B 0 = sites z (.inl i) :=
    (congrArg _ (inputRay_zero (actualW z) v)).trans h.2.start
  have dg := (fixed_shape_analytic (sites z (.inl i))).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    0 d c.symm
  constructor
  · have e : (Marks45.shape 0 ∘ B) 0 = ![-1,1,0,-1] := (congrArg _ c).trans (sites_shape z r _)
    have ds := dg.tendsto_slope_zero_right
    change Tendsto (fun t : ℝ => t⁻¹ • ((Marks45.shape 0 ∘ B) (0+t) - (Marks45.shape 0 ∘ B) 0)) _ _ at ds
    rw [e] at ds
    simp only [inputRay_shape,jetSpeed,a.zero,aug_at_zero,ContinuousLinearMap.comp_apply]
    simpa only [zero_add] using! ds
  have td := (piCLM.hasFDerivAt.comp_hasDerivAt 0 d)
  change ∀ᶠ t in 𝓝[>] (0:ℝ), (piCLM ∘ B) t ≠ 0
  rcases i with i|i
  · have nn : (piCLM ∘ B) 0 ≠ 0 := by rw [Function.comp_apply,c]; exact regular_pi z i
    exact (td.continuousAt.eventually_ne nn).filter_mono nhdsWithin_le_nhds
  have aB : AnalyticAt ℝ B 0 := h.1.comp_of_eq (inputRay_analytic _ _) (inputRay_zero _ _)
  apply Filter.Eventually.filter_mono (nhdsGT_le_nhdsNE 0)
  apply (((piCLM.analyticAt _).comp aB).eventually_eq_or_eventually_ne
    (analyticAt_const (v := (0:ℝ)))).resolve_left
  intro he
  have eq : piCLM ∘ B =ᶠ[𝓝 (0:ℝ)] fun _ => (0:ℝ) := he
  exact ok.2.2 (td.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq eq))

#print axioms RayInputs.regular_derivative
#print axioms RayInputs.regular_ray
end
end MF25.Crossing44.Reconstructed
