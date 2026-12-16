import ParitySparseJoint
/-! Use both supporting planes at the hinge. A fixed comparison
plane has a two-sided linearized increment even on a changing mask;
only the endpoint equalities require membership. -/

noncomputable section
namespace MAIS.CoinLine.Parity.Sparse
open Mixed Filter SingleTail MeasureTheory
open scoped Topology Classical
attribute [local irreducible] live
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
variable {η : ℝ} {Y : ℕ → State} {U : Hidden} {t : Site} {j : ℕ}


def wall (Y : ℕ → State) (t : Site) (j n : ℕ) := g (u (Y (J j n))) t

def slope (t : Site) (I : Finset Site) := label t * normal I t

def readPlane (η : ℝ) (Y : ℕ → State) (t : Site) (j : ℕ) (I : Finset Site) (n : ℕ) :=
    (2-curvature η (Y (J j n))) * P Y j n +
    η*label t*dot (gradient0 I) (u (Y (J j n)))

theorem Opp.pairRatio (h : Opp η Y U t) (j : ℕ) :
    ∃ B : ℝ, 0<B ∧ ∀ᶠ n in atTop, P Y j (n+1) ≤ B * P Y j n := by
  obtain ⟨B,hB,hr⟩ := h.rate_abs
  have h1 : Tendsto (fun m : ℕ => m+1) atTop atTop :=
    (tendsto_add_atTop_iff_nat 1).mpr tendsto_id
  refine ⟨B*B,by positivity,?_⟩
  filter_upwards [(J_tendsto j).eventually hr,(h1.comp (J_tendsto j)).eventually hr]
    with n hn hn'
  rw [P,J_next,mul_assoc]
  exact hn'.trans (mul_le_mul_of_nonneg_left hn hB.le)

theorem Opp.projection (h : Opp η Y U t) (e : Phase Y U t j) (I : Hidden) :
    Tendsto (fun n => (dot I (u (Y (J j (n+1)))) - dot I (u (Y (J j n))) -
      η*label t * dot I (gradient0 (M Y j n)) * D Y j n) / P Y j n)
      atTop (𝓝 0) := by
  obtain ⟨B,_,hr⟩ := h.rate_bound
  have h0 : Tendsto (fun n => dot I (pairGradError (M Y j n) (Y (J j n)) (Y (J j n+1))))
      atTop (𝓝 0) := by
    intro s hs
    change ∀ᶠ n in atTop, dot I (pairGradError (M Y j n) (Y (J j n)) (Y (J j n+1))) ∈ s
    filter_upwards [((pair_projection_error_limit h.ha h.hu hr I (live L U)).comp (J_tendsto j)) hs,
      ((pair_projection_error_limit h.ha h.hu hr I (insert t (live L U))).comp (J_tendsto j)) hs]
      with n ha hb
    rcases e.which n with h|h
    · rw [h];exact ha
    · rw [h];exact hb
  have hc := h0.const_mul (η*label t)
  rw [mul_zero] at hc
  refine hc.congr' (.of_forall fun n => ?_)
  have hx := congrArg (dot I) (exact_pair_hidden (M Y j n) (h.hy (J j n)) (h.hy (J j n+1))
      rfl (e.same n) (oriented_as_amplitude (e.pos n))
      (oriented_as_neg_amplitude (e.neg n)) (h.ha0 _))
  simp only [dot_sub_right,dot_add_right,dot_smul_right] at hx
  dsimp only
  rw [J_next,hx]
  apply (eq_div_iff (h.Ppos j n).ne').mpr
  unfold D P amplitude
  ring

theorem Opp.wall_drift (h : Opp η Y U t) (e : Phase Y U t j) :
    Tendsto (fun n => (wall Y t j (n+1)-wall Y t j n-η * slope t (M Y j n)*D Y j n) /
      P Y j n) atTop (𝓝 0) := by
  refine (h.projection e (headVec t)).congr' (.of_forall fun n => ?_)
  rw [dot_head_gate,dot_head_gate,dot_swap,dot_grad]
  unfold wall slope
  ring

theorem Opp.plane_eq (h : Opp η Y U t) (e : Phase Y U t j) (n : ℕ) :
    readPlane η Y t j (M Y j n) n = D Y j n := by
  have hx := scalar_pair_readouts (label_sq t) (h.hy (J j n)) (oriented_as_amplitude (e.pos n))
    (oriented_as_neg_amplitude (e.neg n)) (η:=η)
  rw [grad0_dot_live] at hx
  exact hx.symm

theorem Opp.plane_le (h : Opp η Y U t) (e : Phase Y U t j) (n : ℕ) {I : Finset Site}
    (hi : I=live L U ∨ I=insert t (live L U)) :
    readPlane η Y t j I n ≤ D Y j n := by
  have hcoeff : label t * coeff0 t = weight eps t/2 := by
    unfold coeff0
    linear_combination weight eps t/2 * label_sq t
  have hw := weight_pos input.2.2.1 input.2.2.2.1.le t
  have hd : readPlane η Y t j (insert t (live L U)) n =
      readPlane η Y t j (live L U) n + η * (weight eps t / 2) * wall Y t j n := by
    unfold readPlane
    rw [insert_grad h.tout,dot_add_left,dot_smul_left,dot_head_gate]
    unfold wall
    linear_combination η*g (u (Y (J j n))) t * hcoeff
  rw [←h.plane_eq e n,e.masks]
  change _ ≤ readPlane η Y t j (if 0 < wall Y t j n then insert t (live L U) else live L U) n
  have hc := mul_pos h.he (half_pos hw)
  by_cases hz : 0 < wall Y t j n
  · rw [if_pos hz]
    rcases hi with rfl|rfl
    · rw [hd];exact le_add_of_nonneg_right (mul_pos hc hz).le
    · exact le_rfl
  · rw [if_neg hz]
    rcases hi with rfl|rfl
    · exact le_rfl
    · rw [hd];exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hc.le (le_of_not_gt hz))

def crossCoeff (η : ℝ) (U : Hidden) (I A : Finset Site) :=
    1+(2-limitQ η U)^2+η^2 * dot (gradient0 I) (gradient0 A)

theorem Opp.plane_drift (h : Opp η Y U t) (e : Phase Y U t j) (I : Finset Site) :
    Tendsto (fun n => (readPlane η Y t j I (n+1) - readPlane η Y t j I n -
      (crossCoeff η U I (M Y j n)-1) * D Y j n)/P Y j n -
      (2-limitQ η U)*ell η Y U j n) atTop (𝓝 0) := by
  let Q := limitQ η U
  let κ := 2-Q
  have hu0 : Tendsto (fun n => curvature η (Y (J j n)) - Q) atTop (𝓝 0) := by
    simpa only [Q,Function.comp_apply,sub_self] using
      ((curvature_limit η h.ha h.hu).comp (J_tendsto j)).sub_const Q
  obtain ⟨B,_,hr⟩ := h.pairRatio j
  have hb : ∀ᶠ n in atTop, |P Y j (n+1)/P Y j n| ≤ B := by
    filter_upwards [hr] with n hn
    rw [abs_of_pos (div_pos (h.Ppos j (n+1)) (h.Ppos j n))]
    exact (div_le_iff₀ (h.Ppos j n)).mpr hn
  have hnext : Tendsto (fun m : ℕ => m+1) atTop atTop :=
    (tendsto_add_atTop_iff_nat 1).mpr tendsto_id
  have hc := ((((h.Pdrift e).const_mul κ).add hu0).sub
    (bounded_mul_tends_zero hb (hu0.comp hnext))).add
      ((h.projection e (gradient0 I)).const_mul (η*label t))
  simp only [mul_zero,add_zero,sub_zero] at hc
  refine hc.congr' (.of_forall fun n => ?_)
  have hp := h.Ppos j n
  simp only [Function.comp_apply,readPlane,crossCoeff,κ,Q]
  field_simp
  linear_combination -(η^2 * dot (gradient0 I) (gradient0 (M Y j n)) * D Y j n) * label_sq t

theorem crossCoeff_pos_eventual :
    ∀ᶠ η : ℝ in 𝓝 0, ∀ U : Hidden, ∀ I A : Finset Site, 0 < crossCoeff η U I A := by
  have hs : ∀ᶠ η : ℝ in 𝓝 0, ∀ I A : Finset Site,
      0 < 1+η^2 * dot (gradient0 I) (gradient0 A) := by
    refine eventually_all.mpr fun I => eventually_all.mpr fun A => ?_
    have hh : Continuous (fun x : ℝ => 1+x^2*dot (gradient0 I) (gradient0 A)) := by fun_prop
    exact (hh.tendsto 0).eventually (lt_mem_nhds (by norm_num))
  filter_upwards [hs] with η h U I A
  unfold crossCoeff
  linarith only [h I A,sq_nonneg (2-limitQ η U)]

#print axioms Opp.wall_drift
#print axioms Opp.plane_drift
#print axioms crossCoeff_pos_eventual
end MAIS.CoinLine.Parity.Sparse
end
