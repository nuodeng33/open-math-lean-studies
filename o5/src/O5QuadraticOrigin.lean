module

public import O5QuadraticLiftDynamics
public import O5LieTensor

@[expose] public section

/-! The rescaled endpoint exists on every physical zero-collapse path,
and its exact polynomial lift carries both terminal cases. -/
open MAIS.SelectionRadial MAIS.SelectionNonzeroLimit MAIS.SelectionSupport Filter Set
open scoped Topology
namespace MAIS.O5Regular
noncomputable section
variable {G I : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]

theorem rescaled_profile_of_quadratic_collapse {rate : ℝ} (hr : 0 < rate)
    {p : ℝ → Params I G} (hp : QuadraticPath rate p) (h0 : Tendsto p atTop (𝓝 0)) :
    ∃ Z : Params I G, Tendsto (fun t => Real.exp ((2*rate)*t) • p t) atTop (𝓝 Z) := by
  let K := 24*(Fintype.card I:ℝ)
  let r := (2*rate)/(8*(K+1))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hr' : 0 < r := by dsimp [r]; positivity
  have hsmall : 4*K*r < 2*rate := by
    dsimp only [r]
    have h := (show 0 < (8*(K+1):ℝ) by positivity)
    rw [← mul_div_assoc,div_lt_iff₀ h]
    nlinarith only [hK,hr,mul_nonneg hK hr.le]
  have hN : Tendsto (fun t => ‖p t‖) atTop (𝓝 0) := by simpa using h0.norm
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hN.eventually_lt_const hr')
  let U := max T 0
  let q := fun t : ℝ => p (t+U)
  have hU : 0 ≤ U := le_max_right _ _
  have hq : QuadraticPath rate q := by
    refine ⟨hp.1.comp (by fun_prop) (fun t ht => add_nonneg ht hU),fun t ht => ?_⟩
    obtain ⟨v,hv,hg⟩ := hp.2 (t+U) (add_pos_of_pos_of_nonneg ht hU)
    refine ⟨v,?_ ,fun d => hg d⟩
    have h := hv.scomp t ((hasDerivAt_id t).add_const U)
    simpa [q,Function.comp_def] using h
  have hq0 : ‖q 0‖ ≤ r := by simpa [q] using (hT U (le_max_left _ _)).le
  obtain ⟨Z,hZ,-⟩ := small_actual_profile hr hr' hq hq0 hsmall
  refine ⟨Real.exp ((2*rate)*U) • Z,?_⟩
  have hshift : Tendsto (fun t : ℝ => t-U) atTop atTop := by
    refine tendsto_atTop.mpr fun b => (eventually_ge_atTop (b+U)).mono fun t ht => ?_
    exact le_sub_iff_add_le.mpr ht
  have hC : Continuous (fun x : Params I G => Real.exp ((2*rate)*U) • x) := by fun_prop
  have h := hC.continuousAt.tendsto.comp (hZ.comp hshift)
  refine h.congr fun t => ?_
  change Real.exp ((2*rate)*U) • (Real.exp ((2*rate)*(t-U)) • p (t-U+U)) =
    Real.exp ((2*rate)*t) • p t
  rw [sub_add_cancel,smul_smul,← Real.exp_add]
  congr 2
  ring

private theorem continuous_quadState : Continuous (fun u : ℝ × Params I G => quadState u.1 u.2) := by
  apply continuous_pi
  rintro (u | (k | (⟨a,b,c⟩ | ⟨a,b⟩)))
  · exact continuous_fst
  · rcases k with ⟨j,i,a⟩
    fin_cases j <;> simp [quadState,parameterAt] <;> fun_prop
  · change Continuous (fun u : ℝ × Params I G => Real.exp (u.1^3*quadraticLogits u.2 a b c))
    unfold quadraticLogits
    fun_prop
  · change Continuous (fun u : ℝ × Params I G =>
      (∑ c, Real.exp (u.1^3*quadraticLogits u.2 a b c))⁻¹)
    apply Continuous.inv₀
    · refine continuous_finsetSum _ (fun c _ => ?_)
      unfold quadraticLogits
      fun_prop
    · intro u
      exact (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'

theorem inverse_profile_dichotomy {rate : ℝ} (hr : 0 < rate)
    {p : ℝ → Params I G} (hp : QuadraticPath rate p) (h0 : Tendsto p atTop (𝓝 0)) :
    let z := quadraticInverseParams (2*rate) p
    (∀ᶠ s : ℝ in 𝓝[>] 0, quadraticCentered (z s) = 0) ∨
    ∃ (n : ℕ) (U : G × G × G → ℝ), U ≠ 0 ∧
      Tendsto (fun s (k : G × G × G) =>
        quadraticCentered (z s) k.1 k.2.1 k.2.2 / s^n) (𝓝[>] 0) (𝓝 U) := by
  obtain ⟨Z,hZ⟩ := rescaled_profile_of_quadratic_collapse hr hp h0
  let z := quadraticInverseParams (2*rate) p
  let w := fun s : ℝ => if s=0 then Z else z s
  have hzlim : Tendsto z (𝓝[>] 0) (𝓝 Z) := quadraticInverseParams_limit (by positivity) hZ
  have hwz : w =ᶠ[𝓝[>] 0] z := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with s hs
    simp [w,(ne_of_gt hs : s ≠ 0)]
  have hw : ContinuousOn w (Icc 0 (1/2:ℝ)) := by
    intro s hs
    by_cases hs0 : s = 0
    · subst s
      have hc : ContinuousWithinAt w (Ioi 0) 0 := by
        change Tendsto w (𝓝[>] 0) (𝓝 (w 0))
        simpa [w] using hzlim.congr' hwz.symm
      have hC := hc.union (continuousWithinAt_singleton (f := w) (x := (0:ℝ)))
      apply hC.mono
      intro s hs
      rcases eq_or_lt_of_le hs.1 with hh | hh
      · exact Or.inr hh.symm
      · exact Or.inl hh
    · have hpos := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      have hh := hasDerivAt_quadraticInverseParams hr hp hpos (hs.2.trans_lt (by norm_num))
      have heq : w =ᶠ[𝓝 s] z := by
        filter_upwards [lt_mem_nhds hpos] with u hu
        simp [w,hu.ne']
      exact (hh.congr_of_eventuallyEq heq).continuousAt.continuousWithinAt
  let X : ℝ → QuadAxis I G → ℝ := fun s => quadState s (w s)
  let Q : G × G × G → QuadPoly I G := fun k => quadraticCenteredPoly k.1 k.2.1 k.2.2
  have hXC : ContinuousOn X (Icc 0 (1/2:ℝ)) :=
    continuous_quadState.continuousOn.comp (continuous_id.continuousOn.prodMk hw) (mapsTo_univ _ _)
  have hXD (s : ℝ) (hs : s ∈ Ioc (0:ℝ) (1/2:ℝ)) (i : QuadAxis I G) :
      HasDerivAt (fun t => X t i) (MvPolynomial.eval (X s) (quadraticLiftField rate i)) s := by
    have hDer := physical_polynomial_lift hr hp hs.1 (hs.2.trans_lt (by norm_num)) i
    have heq : (fun t => X t i) =ᶠ[𝓝 s] (fun t => quadState t (z t) i) := by
      filter_upwards [lt_mem_nhds hs.1] with t ht
      simp [X,w,ht.ne']
    simpa only [X,w,if_neg hs.1.ne'] using hDer.congr_of_eventuallyEq heq
  rcases MAIS.O5Lie.finite_output_dichotomy (quadraticLiftField rate) X Q
    (by norm_num : 0 < (1/2:ℝ)) hXC hXD with h | ⟨n,U,hU,h⟩
  · left
    filter_upwards [h,hwz] with s hS hW
    funext a b c
    have hV := congrFun hS (a,b,c)
    simpa [X,Q,eval_quadraticCenteredPoly,hW] using hV
  · right
    refine ⟨n,U,hU,h.congr' ?_⟩
    filter_upwards [hwz] with s hs
    funext k
    simp [X,Q,eval_quadraticCenteredPoly,hs,z]

end
end MAIS.O5Regular
#print axioms MAIS.O5Regular.rescaled_profile_of_quadratic_collapse
#print axioms MAIS.O5Regular.inverse_profile_dichotomy
