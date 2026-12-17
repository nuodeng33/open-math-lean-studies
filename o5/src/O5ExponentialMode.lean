module

public import O5ExponentialArcLength
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section

/-! The actual a.e. finite-symmetric-face equation has a nonzero leading
exponential without assuming the energy, angular direction, or renormalized
radius converge. The compact local Lipschitz inputs are exact
regularity obligations for the physical residual path. -/
open Filter MeasureTheory Set InnerProductSpace
open scoped Topology Interval NNReal
namespace MAIS.O5ExponentialAngular
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype F]
  [FiniteDimensional ℝ E] [CompleteSpace E]

set_option maxHeartbeats 1000000 in
theorem finite_face_exponential_mode (A : F → E →L[ℝ] E)
    (hA : ∀ i, (A i).toLinearMap.IsSymmetric)
    (face : ℝ → F) (u e : ℝ → E) (energy : ℝ → ℝ) (T b M K : ℝ)
    (hb : 0 < b) (hM0 : 0 ≤ M) (hK : 0 ≤ K)
    (hnz : ∀ t ≥ T, u t ≠ 0)
    (hE : ContinuousOn energy (Ici T))
    (hL : LocallyLipschitzOn (Ici T) (rayEnergy energy b M))
    (hLC : ∀ a c, T ≤ a → a ≤ c → ∃ C : ℝ≥0,
      LipschitzOnWith C (rayEnergy energy b M) (Icc a c))
    (hLog : ∀ a c, T ≤ a → a ≤ c → ∃ C : ℝ≥0,
      LipschitzOnWith C (fun t => Real.log ‖u t‖) (Icc a c))
    (hXL : ∀ a c, T ≤ a → a ≤ c → ∃ C : ℝ≥0,
      LipschitzOnWith C (fun t => unit (u t)) (Icc a c))
    (hsel : ∀ t ≥ T, energy t = ray (A (face t)) (unit (u t))/2)
    (hM : 1 ≤ 2*M*b-(2*K)^2/2)
    (hder : ∀ᵐ t : ℝ, T < t →
        HasDerivAt u (A (face t) (u t)+e t) t ∧ ‖e t‖ ≤ K*Real.exp (-b*t)*‖u t‖) :
    ∃ dStar : ℝ, ∃ w : E, w ≠ 0 ∧
        Tendsto (fun t => Real.exp (-dStar*t) • u t) atTop (𝓝 w) := by
  obtain ⟨d,hd,hn⟩ := ray_limit_of_relative_linear A hA face u e energy T b M K
    hb hM0 hnz hE hL hsel hM hder
  let H := fun t => rayEnergy energy b M t + d/2
  let X := fun t => unit (u t)
  let v := fun t => tangentVelocity (A (face t)) (u t) (e t)
  let q := fun t => A (face t) (X t) - ray (A (face t)) (X t) • X t
  let z := fun t => Real.exp (-b*t)
  let D := fun t => ‖deriv X t‖
  let Hd := fun t => -inner ℝ (q t) (v t)-2*M*b*(z t)^2
  let g := fun t => Real.log ‖u t‖
  let err := fun t => deriv g t-d
  have hZ (t : ℝ) : 0 < z t := Real.exp_pos _
  have hz_lim : Tendsto z atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hb))
  have hZm : Measurable z := by dsimp [z]; fun_prop
  have hDm : Measurable D := by
    letI : MeasurableSpace E := borel E
    letI : BorelSpace E := ⟨rfl⟩
    exact (measurable_deriv X).norm
  have herrm : Measurable err := (measurable_deriv g).sub_const _
  have hEL : Tendsto energy atTop (𝓝 (d/2)) := by
    apply (hd.div_const 2).congr'
    filter_upwards [eventually_ge_atTop T] with t ht
    exact (hsel t ht).symm
  have hHL : Tendsto H atTop (𝓝 0) := by
    have he := (hEL.neg.add ((hz_lim.pow 2).const_mul M)).add_const (d/2)
    simpa only [H,rayEnergy,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero,neg_add_cancel] using he
  have hCorr := ae_corrected_energy_of_relative_linear A hA face u e energy T b M K hnz hE hsel hM hder
  have hDiss : ∀ᵐ t : ℝ, T < t → HasDerivAt H (Hd t) t ∧ (D t)^2/2+(z t)^2 ≤ -Hd t := by
    filter_upwards [hCorr] with t ht htT
    obtain ⟨ha,_,hh,hb⟩ := ht htT
    refine ⟨hh.add_const _,?_⟩
    change (‖deriv X t‖)^2/2+(z t)^2 ≤ _
    rw [ha.deriv]
    exact hb.trans_eq (by dsimp [Hd]; ring)
  have shiftLip {C : ℝ≥0} {S : Set ℝ} (hh : LipschitzOnWith C (rayEnergy energy b M) S) :
      LipschitzOnWith C H S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [H,dist_add_right] using hh.dist_le_mul x hx y hy
  have hHLip : LocallyLipschitzOn (Ici T) H := by
    intro t ht
    obtain ⟨C,U,hU,hLip⟩ := hL ht
    refine ⟨C,U,hU,?_⟩
    exact shiftLip hLip
  have hpos : ∀ t ≥ T, 0 < H t := positive_gap_on_tail_of_strict_descent hHLip hn
    (hDiss.mono fun t ht htT => ⟨(ht htT).1, by
      nlinarith only [(ht htT).2,sq_nonneg (D t),sq_pos_of_pos (hZ t)]⟩)
  have hHLipC (a c : ℝ) (ha : T ≤ a) (hac : a ≤ c) : ∃ L : ℝ≥0,
      LipschitzOnWith L H (Icc a c) :=
    let ⟨L,hL'⟩ := hLC a c ha hac
    ⟨L,shiftLip hL'⟩
  obtain ⟨δ,L,hδ,hL0,hSlope⟩ := exists_square_root_slope (H := fun _ => E)
    (fun i => (A i).toLinearMap) hA d (2*K) M (by positivity) hM0
  obtain ⟨ε,B,hε,hB,hRb⟩ := exists_log_radial_error_bound A hA d K hK
  let κ := min δ ε
  have hκ : 0 < κ := lt_min hδ hε
  have hNear : ∀ᶠ t in atTop, |ray (A (face t)) (X t)-d| < κ := by
    filter_upwards [Metric.tendsto_nhds.mp hd κ hκ] with t ht
    simpa only [Real.dist_eq] using ht
  obtain ⟨U,hU⟩ := eventually_atTop.mp hNear
  let a := max T U
  have ha : T ≤ a := le_max_left _ _
  have hau : U ≤ a := le_max_right _ _
  have hAng : ∀ᵐ t : ℝ, a < t →
      HasDerivAt H (Hd t) t ∧ 0 ≤ D t ∧ 0 ≤ (z t)^2 ∧
      (1/2 : ℝ)*((D t)^2+(z t)^2) ≤ -Hd t ∧
      (H t) ^ (1/2:ℝ) ≤ (L+1)*MAIS.SelectionAngularLength.totalSpeed D (fun t => (z t)^2) t := by
    filter_upwards [hDiss,hCorr,hder] with t ht hc hdt hat
    have htT := ha.trans_lt hat
    obtain ⟨hv,_,_,_⟩ := hc htT
    have hv' : HasDerivAt X (v t) t := hv
    have hDn : D t = ‖v t‖ := by change ‖deriv X t‖ = ‖v t‖; rw [hv'.deriv]
    have hs := hSlope (face t) (X t) (v t) (removeRadial (X t) (‖u t‖⁻¹ • e t)) (z t)
      (norm_unit (hnz t htT.le))
      ((hU t (hau.trans hat.le)).le.trans (min_le_left _ _)) (hZ t).le
      (tangentVelocity_split (A (face t)) (u t) (e t)) (by
        exact (relative_to_tangent_and_radial (A (face t)) (hnz t htT.le) (hdt htT).2).1)
    refine ⟨(ht htT).1, norm_nonneg _,sq_nonneg _, by nlinarith only [(ht htT).2,sq_nonneg (z t)],?_⟩
    rw [← Real.sqrt_eq_rpow,
      MAIS.SelectionAngularLength.totalSpeed, Real.sqrt_sq (hZ t).le,hDn]
    have he : H t = (d-ray (A (face t)) (X t))/2+M*(z t)^2 := by
      dsimp [H,rayEnergy,z,X]
      rw [hsel t htT.le]
      ring
    rw [he]
    exact hs.trans (by gcongr; linarith only [])
  have hIS := finite_squared_speed_of_gap hn (fun t ht => hHLipC T t le_rfl ht) hDm hZm hDiss
  have hPath (a c : ℝ) (ha : T ≤ a) (hac : a ≤ c) :
      dist (X a) (X c) ≤ ∫ t in a..c, D t := by
    obtain ⟨C,hC⟩ := hXL a c ha hac
    have hID : IntervalIntegrable D volume a c := by
      have hIQ := hIS.mono_set (show Ioc a c ⊆ Ioi T from fun t ht => ha.trans_lt ht.1)
      have h1 : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc a c) volume :=
        (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume a c).1
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hac).mpr
        ((h1.add hIQ).mono' hDm.aestronglyMeasurable (.of_forall fun t => ?_))
      have h0 : 0 ≤ D t := norm_nonneg _
      change ‖D t‖ ≤ 1+((D t)^2+(z t)^2)
      rw [Real.norm_of_nonneg h0]
      nlinarith only [sq_nonneg (D t-1/2),sq_nonneg (z t)]
    apply integral_arc_length_of_ae_deriv hac hC ?_ hID
    filter_upwards [hCorr] with t h hh
    exact ((h (ha.trans_lt hh.1)).1.differentiableAt).hasDerivAt
  obtain ⟨x,hx⟩ := MAIS.SelectionAngularLength.angular_limit (H := H) (Hdot := Hd) (D := D)
    (s := fun t => (z t)^2) (a := a) (α := 1/2) (c := 1/2) (K := L+1)
    (γ := X) (by norm_num) (by norm_num) (by norm_num) (by linarith only [hL0])
    (fun t ht => hpos t (ha.trans ht)) hHL (fun x y hx hy => hHLipC x y (ha.trans hx) hy)
    hDm (hZm.pow_const 2) hAng (fun x y hx hy => hPath x y (ha.trans hx) hy)
  have hIZ : IntegrableOn z (Ioi a) volume := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) a
  have hI0 := ((hIS.mono_set (fun _ ht => ha.trans_lt ht)).const_mul B).add (hIZ.const_mul K)
  have hIr : IntegrableOn err (Ioi a) volume := by
    apply hI0.mono' herrm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae hCorr,ae_restrict_of_ae hder]
      with t ht hc hdt
    have htT := ha.trans_lt ht
    obtain ⟨hv,hr,_,_⟩ := hc htT
    have hv' : HasDerivAt X (v t) t := hv
    have hr' : HasDerivAt g (logRadiusVelocity (A (face t)) (u t) (e t)) t := hr
    change ‖deriv g t-d‖ ≤ B*(‖deriv X t‖^2+z t^2)+K*z t
    rw [hv'.deriv,hr'.deriv,Real.norm_eq_abs]
    exact hRb (face t) (u t) (e t) (z t) (hnz t htT.le)
        ((hU t (hau.trans ht.le)).le.trans (min_le_right _ _)) (hZ t).le (hdt htT).2
  refine ⟨d, true_mode_of_ae_radial_velocity (T := a) (dStar := d)
    (fun t ht => hnz t (ha.trans ht)) hx hIr ?_ ?_⟩
  · intro t ht
    obtain ⟨C,hCL⟩ := hLog a t ha ht
    have hm : LipschitzWith ‖(d:ℝ)‖₊ (fun s : ℝ => d*s) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      change dist (d*x) (d*y) ≤ ‖d‖ * dist x y
      rw [Real.dist_eq,Real.dist_eq,← mul_sub,abs_mul,Real.norm_eq_abs]
    exact ⟨C+‖(d:ℝ)‖₊, hCL.sub hm.lipschitzOnWith⟩
  · filter_upwards [hCorr] with t ht hta
    obtain ⟨_,hr,_,_⟩ := ht (ha.trans_lt hta)
    have hr' : HasDerivAt g (logRadiusVelocity (A (face t)) (u t) (e t)) t := hr
    change HasDerivAt g (d+(deriv g t-d)) t
    rw [hr'.deriv]
    exact hr'.congr_deriv (by ring)

#print axioms finite_face_exponential_mode
end
end MAIS.O5ExponentialAngular
