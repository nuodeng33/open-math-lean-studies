import PhysicalJetNear

/-! Opposite nonzero leading terms of the reciprocal positions on
the two actual mixed sheets, using the same good directions. -/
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

theorem reciprocal_nonzero {g f : ℝ → ℝ} {a b : ℝ}
    (hf : Tendsto (fun t : ℝ => t⁻¹ * f (t^2)) (𝓝[>] 0) (𝓝 a))
    (hg : Tendsto (fun t : ℝ => t⁻¹ * g (t^2)) (𝓝[>] 0) (𝓝 b)) (hne : a ≠ b) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), f t ≠ g t := by
  apply sqrt_eventually_right
  filter_upwards [(hf.sub hg).eventually_ne (sub_ne_zero.mpr hne)] with t he
  intro h
  exact he (sub_eq_zero.mpr (congrArg (t⁻¹ * ·) h))

theorem MatrixInputs.position_separation (a : MatrixInputs z J) (r : AtRoot z)
    (g : Germs y (actualW z) (sites z) L W b u S ρ)
    (ch : chamber σ (signedD W (0,along0 (actualW z)) (init4 (actualW z)) v))
    (ok : jetGood z (jetKernel z) J v) (j : Fin 3) (vis : included σ (mixed j)) :
    let q := inputRay (actualW z) v
    let B := fun (i : Bool) t => b (mixed j) i (q t)
    ∃ m : Marks45.Chart → ℝ, ∃ c : ℝ, c ≠ 0 ∧
      (m = Marks45.plus ∨ m = Marks45.minus) ∧
      (∀ i, Tendsto (fun t => m (B i t)) (𝓝[>] (0:ℝ)) (𝓝 0)) ∧
      (∀ i, Tendsto (fun t => t⁻¹ * m (B i (t^2))) (𝓝[>] (0:ℝ)) (𝓝 (if i then c else -c))) ∧
      (∀ i, ∀ᶠ t in 𝓝[>] (0:ℝ), Marks45.root (B i t) (m (B i t)) ∧ m (B i t) ≠ 0) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), m (B false t) ≠ m (B true t) := by
  let w := actualW z
  let q := inputRay w v
  let x := sites z (mixed j)
  let wall := fun p => W p j.succ
  let B := fun (i : Bool) t => b (mixed j) i (q t)
  obtain ⟨R,hR,R0,e⟩ := g.folds j
  have sh : Sheets (Sys y) (rootParams w) x wall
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
      fun t => Marks45.model 0 x + t^2 • kick v := by
    filter_upwards [hf i] with t ht
    exact inputRay_model r (mixed j) ht
  have ss : sigmaCLM x = finitePos z j := zero_add _
  have pp : piCLM x = 0 := zero_mul _
  have sn : sigmaCLM x ≠ 0 := ss.symm ▸ finite_nonzero z j
  obtain ⟨m,am,m0,em,mdef⟩ := zero_position sn pp
  have A := a.toRayInputs r
  have d (i) := (jet_lift (hu i) (hu0 i) (fixed_model_analytic x) (A.tangent j)
    (A.normal j) (a.inv _) (curve i)).1
  have n (i) := kernel_speed_ne (hu i) (hu0 i) (fixed_model_analytic x) (A.tangent j)
    (A.normal j) (a.inv _) (curve i) (ok.2.1 j)
  let c (i) := sigmaCLM (deriv (U i) 0)
  have delta (i) : HasDerivAt (m ∘ U i) (c i) 0 := by
    apply position_jet sn am m0 em (hu i) (hu0 i)
    calc
      _ = piCLM (c i • jetKernel z (mixed j)) := congrArg piCLM (d i)
      _ = c i * sigmaCLM x := by rw [map_smul,smul_eq_mul,(mixed_kernel r j).2.1,ss]
  have lim (i) : Tendsto (fun t => t⁻¹ * m (B i (t^2))) (𝓝[>] (0:ℝ)) (𝓝 (c i)) := by
    have h : Tendsto (fun t => t⁻¹ * m (U i t)) (𝓝[>] (0:ℝ)) (𝓝 (c i)) := by
      have e0 : m (U i 0) = 0 := (congrArg m (hu0 i)).trans m0
      simpa only [Function.comp_apply,zero_add,e0,sub_zero,smul_eq_mul] using!
        (delta i).tendsto_slope_zero_right
    apply h.congr'
    filter_upwards [hbe i] with t ht
    rw [ht]
  have sign : c false = -c true := by unfold c; rw [opp,map_neg]
  have at0 (i) : Tendsto (B i) (𝓝[>] (0:ℝ)) (𝓝 x) := by
    have tq : Tendsto q (𝓝[>] (0:ℝ)) (𝓝 (rootParams w)) :=
      h0 ▸ ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have c0 : b (mixed j) i (rootParams w) = x := (g.data.folds j).through i
    rw [←c0]
    exact (g.data.folds j).cont i |>.tendsto.comp tq
  refine ⟨m,c true,n true,mdef,fun i => ?_,fun i => ?_,fun i => ?_,?_⟩
  · simpa only [m0] using! am.continuousAt.tendsto.comp (at0 i)
  · cases i
    · rw [←sign]
      exact lim false
    exact lim true
  · refine ((at0 i).eventually em).and ?_
    apply sqrt_eventually_right
    filter_upwards [(lim i).eventually_ne (n i)] with t hn
    exact fun e => hn (by rw [e,mul_zero])
  have neq : c false ≠ c true := by
    intro hh
    exact n true (show c true = 0 by linarith only [sign,hh])
  exact reciprocal_nonzero (f := m ∘ B false) (g := m ∘ B true) (lim false) (lim true) neq

#print axioms MatrixInputs.position_separation
end
end MF25.Crossing44.Reconstructed
