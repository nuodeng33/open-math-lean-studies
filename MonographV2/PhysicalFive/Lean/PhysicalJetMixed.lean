import PhysicalJetBase
import CubicWitness

/-! A visible mixed site on an actual signed ray gives two analytic lifts,
one common first-order shape velocity and no same-fold collision. -/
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

theorem RayInputs.generic (a : RayInputs z k J) : Generic univ (jetGood z k J) := by
  have c := cone_avoid (jetOdd z k J) a.cubic
  have f := cone_avoid (fun j => sigmaCLM ∘L J (mixed j) ∘L kick) a.fold
  have p := cone_avoid (fun _ : Unit => piCLM ∘L J contactSite ∘L kick) (fun _ => a.contact)
  have q : Generic univ (fun v => piCLM (J contactSite (kick v)) ≠ 0) := by
    simpa only [ContinuousLinearMap.comp_apply,forall_const] using p
  exact c.and isOpen_univ (f.and isOpen_univ q)

theorem mixed_visible_derivative
    (g : Germs y (actualW z) (sites z) L W b u S ρ)
    (ch : chamber σ (signedD W (0,along0 (actualW z)) (init4 (actualW z)) v))
    (j : Fin 3) (vis : included σ (mixed j)) :
    0 < deriv ((fun q => W q j.succ) ∘ inputRay (actualW z) v) 0 := by
  have d := g.signed.chart.analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (signedRay_deriv (0,along0 (actualW z)) (init4 (actualW z)) v)
    (signedRay_zero _ _ _).symm
  let E : Transition45.Shape →L[ℝ] ℝ := ContinuousLinearMap.proj (R:=ℝ) j.succ
  have he : deriv ((fun q => W q j.succ) ∘ inputRay (actualW z) v) 0 =
      signedD W (0,along0 (actualW z)) (init4 (actualW z)) v j.succ :=
    (E.hasFDerivAt.comp_hasDerivAt 0 d).deriv
  rw [he]
  exact (ch.positive j.succ).mpr vis

theorem RayInputs.mixed_ray (a : RayInputs z k J) (r : AtRoot z)
    (g : Germs y (actualW z) (sites z) L W b u S ρ)
    (ch : chamber σ (signedD W (0,along0 (actualW z)) (init4 (actualW z)) v))
    (ok : jetGood z k J v) (j : Fin 3) (vis : included σ (mixed j)) :
    let q := inputRay (actualW z) v
    (∀ i, Tendsto (fun t : ℝ => t⁻¹ • (Shp y (q t,b (mixed j) i (q t))- ![-1,1,0,-1]))
      (𝓝[>] 0) (𝓝 (jetSpeed z k J (mixed j) v))) ∧
    (∀ i, ∀ᶠ t in 𝓝[>] (0:ℝ), positionProduct (q t,b (mixed j) i (q t)) ≠ 0) ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), Shp y (q t,b (mixed j) false (q t)) ≠ Shp y (q t,b (mixed j) true (q t)) := by
  let w := actualW z
  let q := inputRay w v
  let wall := fun p => W p j.succ
  let B := fun i t => b (mixed j) i (q t)
  obtain ⟨R,hR,R0,e⟩ := g.folds j
  have sh : Sheets (Sys y) (rootParams w) (sites z (mixed j)) wall
      (fun i p => R (p,radical i (wall p))) := by
    have he : b (mixed j) = (fun i p => R (p,radical i (wall p))) := funext fun i => funext (e i)
    rw [←he]
    exact g.data.folds j
  have pos := mixed_visible_derivative g ch j vis
  have ha := inputRay_analytic w v
  have h0 := inputRay_zero w v
  obtain ⟨U,hu,hu0,he,hf⟩ := square_physical_residual sh hR R0
    (transition_model_analytic y.a y.b y.c _) ha h0 pos
  have opp := radical_pair_tangent hR sh.analytic ha h0 sh.wall_zero pos U hu he
  have hbe (i) : ∀ᶠ t in 𝓝[>] (0:ℝ), U i t = B i (t^2) := by
    filter_upwards [he i] with t ht
    exact ht.trans (e i _).symm
  have curve (i) : Marks45.model 0 ∘ U i =ᶠ[𝓝 (0:ℝ)]
      fun t => Marks45.model 0 (sites z (mixed j)) + t^2 • kick v := by
    filter_upwards [hf i] with t ht
    exact inputRay_model r (mixed j) ht
  have res := mixed_pair_ray hu hu0 opp hbe (fixed_model_analytic _)
    (a.tangent j) (a.normal j) (a.inv _) curve (ok.2.1 j) piCLM (a.product j)
    (fixed_shape_analytic _) (a.shape j) (ok.1 j)
  rw [sites_shape z r] at res
  simp only [inputRay_shape]
  exact res

#print axioms RayInputs.generic
#print axioms mixed_visible_derivative
#print axioms RayInputs.mixed_ray
end
end MF25.Crossing44.Reconstructed
