import ParitySparsePhase
import ParitySparseDrift
import ParitySparseActual
import ParityNeutralCertSeal
/-! Reserve and paired-readout evolution on the actual oriented tail.
No smooth continuation beyond a changed mask. -/

noncomputable section
namespace MAIS.CoinLine.Parity.Sparse
open Mixed Filter SingleTail MeasureTheory
open scoped Topology Classical
attribute [local irreducible] live
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
variable {η : ℝ} {Y : ℕ → State} {U : Hidden} {t : Site} {j : ℕ}

def theta (η : ℝ) (U : Hidden) (t : Site) :=
  projTheta η (2-limitQ η U) (live L U) t

def coeff (η : ℝ) (U : Hidden) (t : Site) := 1-theta η U t * (2-limitQ η U)

theorem Opp.theta_pos (h : Opp η Y U t) : 0 < theta η U t := by
  have hh := size_positive h.hH
  have hk := sub_pos.mpr h.hqu
  have he := h.he
  unfold theta projTheta
  positivity

theorem Opp.coeff_pos (h : Opp η Y U t) : 0 < coeff η U t :=
  projected_coefficient_pos h.he (sub_pos.mpr h.hqu) h.hH

theorem Opp.Wlim (h : Opp η Y U t) (j : ℕ) : Tendsto (W η Y U t j) atTop (𝓝 0) := by
  let H := commonTangent (live L U) t
  have hcont : Continuous (dot H) := by unfold dot;fun_prop
  have h0 : Tendsto (fun n => dot H (u (Y (J j n))-U)) atTop (𝓝 0) := by
    simpa only [sub_self,Function.comp_apply,show dot H 0=0 by simp [dot]]
      using (hcont.tendsto _).comp ((h.hu.comp (J_tendsto j)).sub_const U)
  have hp := h.Plim j
  simpa only [mul_zero,add_zero,sub_zero] using
    hp.sub ((((hp.const_mul (2-limitQ η U)).add (h0.const_mul (η*label t)))).const_mul (theta η U t))

theorem Opp.shift_err (h : Opp η Y U t) (e : Phase Y U t j) :
    Tendsto (fun n => dot (gradient0 (M Y j n)) (gradient (Y (J j n)) (M Y j n)) -
      size (gradient0 (M Y j n))) atTop (𝓝 0) := by
  intro s hs
  let F := live L U
  let G := insert t F
  change ∀ᶠ n in atTop, dot (gradient0 (M Y j n)) (gradient (Y (J j n)) (M Y j n)) -
      size (gradient0 (M Y j n)) ∈ s
  filter_upwards [((grad_proj_error_limit h.ha h.hu F).comp (J_tendsto j)) hs,
    ((grad_proj_error_limit h.ha h.hu G).comp (J_tendsto j)) hs] with n hF hG
  rcases e.which n with h|h
  · rw [h];exact hF
  · rw [h];exact hG

theorem Opp.Wdrift (h : Opp η Y U t) (e : Phase Y U t j) :
    Tendsto (fun n => (W η Y U t j (n+1)-W η Y U t j n)/P Y j n -
      coeff η U t * ell η Y U j n) atTop (𝓝 0) := by
  have hl := (actual_projected_normal_form h.he h.he' h.hy h.ha0 h.ha h.hu h.hAlt
    h.hql h.hqu h.ht h.huniq).comp (J_tendsto j)
  have hm := (h.shift_err e).const_mul (coeff η U t * η^2)
  have hc := hl.add hm
  rw [mul_zero,add_zero] at hc
  have hor (n : ℕ) : phaseOrientation (Y (J j n)) = label t :=
    mul_right_cancel₀ (h.Ppos j n).ne'
      ((oriented_to_abs _).symm.trans (oriented_as_amplitude (e.pos n)))
  refine hc.congr' (.of_forall fun n => ?_)
  have hc' : chordSlope η Y (J j n) =
      dot (gradient0 (M Y j n)) (gradient (Y (J j n)) (M Y j n)) := by
    unfold chordSlope
    rw [grad0_dot_live,grad0_dot_live,e.same n]
    change (dot (gradient0 (M Y j n)) (u (Y (J j n+1))) -
      dot (gradient0 (M Y j n)) (u (Y (J j n)))) / _ = _
    rw [h.hy,hidden_step_gradient,dot_add_right,dot_smul_right,add_sub_cancel_left]
    exact mul_div_cancel_left₀ _ (mul_ne_zero h.he.ne' (h.ha0 _))
  simp only [Function.comp_apply,W,ell,P,←J_next j n,hor,hc',
    coeff,theta,SingleTail.exponent]
  ring
end MAIS.CoinLine.Parity.Sparse
end

/-! A real changing gate is within O(P) of its wall. This bound concerns
the true, discrete, mixed-weight model, not only a limiting Jacobian. -/

noncomputable section
namespace MAIS.CoinLine.Parity.Sparse
open Mixed Filter SingleTail MeasureTheory
open scoped Topology Classical
attribute [local irreducible] live
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
variable {η : ℝ} {Y : ℕ → State} {U : Hidden} {t : Site} {j : ℕ}

theorem Opp.rate_abs (h : Opp η Y U t) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, amplitude Y (n+1) ≤ B * amplitude Y n := by
  obtain ⟨_,B,_,hb,hr⟩ := physical_ratio_bound h.he h.he' h.hy h.ha0 h.ha h.hu h.hAlt h.hql h.hqu
  refine ⟨B,hb,?_⟩
  filter_upwards [hr] with n hn
  exact (div_le_iff₀ (show 0 < amplitude Y n from abs_pos.mpr (h.ha0 _))).mp hn.2

theorem Opp.movement (h : Opp η Y U t) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      |g (u (Y (n+1))) t - g (u (Y n)) t| ≤ C * amplitude Y n := by
  let F := live L U
  let G := insert t F
  let B := |normal F t| + |normal G t| + 1
  have hp : 0 < B := by unfold B;positivity
  refine ⟨η*B,mul_pos h.he hp,?_⟩
  have hF : |normal F t| < B := by unfold B;linarith [abs_nonneg (normal G t)]
  have hG : |normal G t| < B := by unfold B;linarith [abs_nonneg (normal F t)]
  filter_upwards [unique_tie_two_masks h.hu h.ht h.huniq,
    (actual_limit h.ha h.hu F t).abs.eventually (gt_mem_nhds hF),
    (actual_limit h.ha h.hu G t).abs.eventually (gt_mem_nhds hG)] with n hn hm hg
  have hb : |actual (live L (u (Y n))) t (Y n)| ≤ B := by
    rcases hn with h|h
    · rw [h];exact le_of_lt hm
    · rw [h];exact le_of_lt hg
  have hs : g (u (Y (n+1))) t - g (u (Y n)) t =
      η * a (Y n) * actual (live L (u (Y n))) t (Y n) := by
    rw [h.hy]
    unfold g actual u
    rw [full_gate,add_sub_cancel_left]
  rw [hs,abs_mul,abs_mul,abs_of_pos h.he,mul_right_comm η B]
  exact mul_le_mul_of_nonneg_left hb (mul_nonneg h.he.le (abs_nonneg _))

theorem Opp.at_switch (h : Opp η Y U t) (e : Phase Y U t j) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, M Y j n ≠ M Y j (n+1) →
      |g (u (Y (J j n))) t| ≤ C * P Y j n := by
  obtain ⟨C,hC,hM⟩ := h.movement
  obtain ⟨B,hB,hR⟩ := h.rate_abs
  let z := fun m => g (u (Y m)) t
  have hshift : Tendsto (fun m : ℕ => m+1) atTop atTop :=
    (tendsto_add_atTop_iff_nat 1).mpr tendsto_id
  refine ⟨C*B+C,by positivity,?_⟩
  filter_upwards [(J_tendsto j).eventually hM,(J_tendsto j).eventually hR,
    (hshift.comp (J_tendsto j)).eventually hM] with n h0 hR h1
  intro hv
  have hu : ¬(0 < z (J j n) ↔ 0 < z (J j n+2)) := by
    intro ht
    apply hv
    rw [e.masks,e.masks,J_next]
    simp only [z] at ht
    simp only [ht]
  calc
    |z (J j n)| ≤ |z (J j n+2) - z (J j n)| := by
      by_cases hh : 0 < z (J j n)
      · have hs : z (J j n+2) ≤ 0 := le_of_not_gt fun h2 => hu (iff_of_true hh h2)
        rw [abs_of_pos hh,abs_of_nonpos (sub_nonpos.mpr (hs.trans hh.le))]
        linarith
      · have hs : 0 < z (J j n+2) := of_not_not fun h2 => hu (iff_of_false hh h2)
        rw [abs_of_nonpos (le_of_not_gt hh),abs_of_pos (sub_pos.mpr ((le_of_not_gt hh).trans_lt hs))]
        linarith
    _ ≤ |z (J j n+2)-z (J j n+1)| + |z (J j n+1)-z (J j n)| :=
      abs_sub_le _ _ _
    _ ≤ C * (B * P Y j n) + C * P Y j n :=
      add_le_add (le_trans h1 (mul_le_mul_of_nonneg_left hR hC.le)) h0
    _ = _ := by ring

#print axioms Opp.at_switch
end MAIS.CoinLine.Parity.Sparse
end

/-! The paired equations put the actual reserve above half the positive
readout in the nonnegative-exponent case. -/

noncomputable section
namespace MAIS.CoinLine.Parity.Sparse
open Mixed Filter SingleTail MeasureTheory
open scoped Topology Classical
attribute [local irreducible] live
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
variable {η : ℝ} {Y : ℕ → State} {U : Hidden} {t : Site} {j : ℕ}

theorem Opp.rate_bound (h : Opp η Y U t) :
    ∃ B : ℝ, 0<B ∧ ∀ᶠ n in atTop, |SingleTail.rate Y n| ≤ B := by
  obtain ⟨l,B,hl,hB,hr⟩ := physical_ratio_bound h.he h.he' h.hy h.ha0 h.ha h.hu h.hAlt h.hql h.hqu
  refine ⟨B,hB,?_⟩
  filter_upwards [hr] with n hn
  simpa only [abs_of_pos (hl.trans_le hn.1)] using hn.2

theorem Opp.Pdrift (h : Opp η Y U t) (e : Phase Y U t j) :
    Tendsto (fun n => (P Y j (n+1)-P Y j n-(2-limitQ η U)*D Y j n)/P Y j n -
      ell η Y U j n) atTop (𝓝 0) := by
  let Q := limitQ η U
  have hct : Tendsto (fun m => curvature η (Y m) - Q) atTop (𝓝 0) := by
    simpa only [Q,sub_self] using (curvature_limit η h.ha h.hu).sub_const Q
  obtain ⟨B,_,hr⟩ := h.rate_bound
  have hz := bounded_mul_tends_zero hr (hct.comp ((tendsto_add_atTop_iff_nat 1).mpr tendsto_id))
  have hc := ((hct.add hz).comp (J_tendsto j)).add ((h.shift_err e).const_mul (η^2))
  rw [mul_zero,add_zero,add_zero] at hc
  refine hc.congr' (.of_forall fun n => ?_)
  have hp := h.Ppos j n
  have he := exact_pair_amplitudes (Q:=Q) (M:=M Y j n) (label_sq t) (h.hy (J j n))
    (h.hy (J j n+1)) rfl (e.same n) (oriented_as_amplitude (e.pos n))
    (oriented_as_neg_amplitude (e.neg n)) (by
      rw [←J_next]; exact oriented_as_amplitude (e.pos (n+1)))
  change 0 < |a (Y (J j n))| at hp
  dsimp only at he
  simp only [Function.comp_apply,id_eq,SingleTail.rate,amplitude,P,D,ell,SingleTail.exponent,J_next]
  rw [he]
  unfold Q
  field_simp
  ring

theorem Opp.WD (h : Opp η Y U t) (e : Phase Y U t j) :
    ∀ᶠ n in atTop, P Y j n - W η Y U t j n ≤
      theta η U t * (D Y j n + (2-limitQ η U)/4*P Y j n) := by
  have hK := sub_pos.mpr h.hqu
  have hJ := ((curvature_limit η h.ha h.hu).comp (J_tendsto j)).eventually
    (gt_mem_nhds (show limitQ η U < limitQ η U+(2-limitQ η U)/4 by linarith))
  have hH : dot (commonTangent (live L U) t) U = 0 := by
    unfold commonTangent
    rw [dot_sub_left,dot_smul_left,gradient_radial (admits_live U) h.hb,dot_head_gate,h.ht,mul_zero,sub_zero]
  filter_upwards [hJ] with n hn
  have he := scalar_pair_readouts (label_sq t) (h.hy (J j n)) (oriented_as_amplitude (e.pos n))
    (oriented_as_neg_amplitude (e.neg n)) (η:=η)
  have hg := oriented_common_below h.tout (e.masks n) h.ho h.hi
  simp only [W,pairReserve,D,P,amplitude]
  rw [dot_sub_right,hH,sub_zero,sub_sub_cancel]
  apply mul_le_mul_of_nonneg_left _ h.theta_pos.le
  rw [he]
  change curvature η (Y (J j n)) < _ at hn
  linarith only [mul_le_mul_of_nonneg_left hg h.he.le,
    mul_le_mul_of_nonneg_right hn.le (abs_nonneg (a (Y (J j n))))]

theorem Opp.Wfloor (h : Opp η Y U t) (e : Phase Y U t j)
    (hF : 0 ≤ SingleTail.exponent η U (live L U))
    (hG : 0 ≤ SingleTail.exponent η U (insert t (live L U))) :
    ∀ᶠ n in atTop, P Y j n/2 ≤ W η Y U t j n := by
  have hC := h.coeff_pos
  unfold coeff at hC
  refine reserve_floor (sub_pos.mpr h.hqu) h.theta_pos (by linarith) (h.Ppos j) (h.Plim j)
    (.of_forall fun n => ?_) (h.WD e) (h.Wdrift e) (h.Pdrift e)
  unfold ell
  rcases e.which n with h|h
  · rw [h];exact hF
  · rw [h];exact hG

#print axioms Opp.Wfloor
end MAIS.CoinLine.Parity.Sparse
end

/-! Reserve size at mask changes only. -/

noncomputable section
namespace MAIS.CoinLine.Parity.Sparse
open Mixed Filter SingleTail MeasureTheory
open scoped Topology Classical
attribute [local irreducible] live
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
variable {η : ℝ} {Y : ℕ → State} {U : Hidden} {t : Site} {j : ℕ}

theorem Opp.tangent_err (h : Opp η Y U t) (e : Phase Y U t j) :
    ∃ R > (0:ℝ), ∀ n : ℕ,
      |label t * (grad0 (Y (J j n)) - dot (commonTangent (live L U) t) (u (Y (J j n)) - U))|
      ≤ R * |g (u (Y (J j n))) t| := by
  let F := live L U
  let r := dot (gradient0 F) (headVec t)/size (headVec t)
  have h0 : dot (commonTangent F t) U = 0 := by
    unfold commonTangent
    rw [dot_sub_left,dot_smul_left,gradient_radial (admits_live U) h.hb,dot_head_gate,h.ht,mul_zero,sub_zero]
  refine ⟨|r|+|coeff0 t|+1,by positivity,fun n => ?_⟩
  let V := Y (J j n)
  have h1 : dot (commonTangent F t) (u V - U) =
      dot (gradient0 F) (u V) - r * g (u V) t := by
    rw [dot_sub_right,h0,sub_zero,commonTangent,dot_sub_left,dot_smul_left,dot_head_gate]
  change |label t * (grad0 V - dot (commonTangent F t) (u V - U))| ≤ _ * |g (u V) t|
  rw [abs_mul,abs_label,one_mul,h1,grad0_single_hinge V h.tout (e.masks n)]
  let z := g (u V) t
  rw [show dot (gradient0 F) (u V) + coeff0 t * max z 0 -
        (dot (gradient0 F) (u V) - r*z) = r*z + coeff0 t * max z 0 by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have hb : |max z 0| ≤ |z| := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self z) (abs_nonneg z)
  change _ ≤ _ * |z|
  linarith only [mul_le_mul_of_nonneg_left hb (abs_nonneg (coeff0 t)),abs_nonneg z]

theorem Opp.Wexit (h : Opp η Y U t) (e : Phase Y U t j) :
    ∃ d > (0:ℝ), ∀ᶠ n in atTop, M Y j n ≠ M Y j (n+1) →
      W η Y U t j n ≤ d * P Y j n := by
  obtain ⟨R,hR,hg⟩ := h.tangent_err e
  obtain ⟨C,hC,hc⟩ := h.at_switch e
  obtain ⟨B,hB,hb⟩ := h.rate_abs
  have hθ := h.theta_pos
  have he := h.he
  have hQ : ∀ᶠ n in atTop, limitQ η U-1 < curvature η (Y (J j n)) :=
    ((curvature_limit η h.ha h.hu).comp (J_tendsto j)).eventually
        (lt_mem_nhds (sub_lt_self _ zero_lt_one))
  refine ⟨1+theta η U t*(B+η*R*C), by positivity, ?_⟩
  filter_upwards [hc,(J_tendsto j).eventually hb,hQ] with n hz hN hcur
  intro hx
  have hT := (le_abs_self _).trans ((hg n).trans (mul_le_mul_of_nonneg_left (hz hx) hR.le))
  have hP := h.Ppos j n
  have hs := scalar_pair_readouts (label_sq t) (h.hy (J j n)) (oriented_as_amplitude (e.pos n))
    (oriented_as_neg_amplitude (e.neg n)) (η:=η)
  change P Y j n - amplitude Y (J j n+1) =
    (2-curvature η (Y (J j n)))*P Y j n+η*label t*grad0 (Y (J j n)) at hs
  change amplitude Y (J j n+1) ≤ B*P Y j n at hN
  have hi : -(B+η*R*C)*P Y j n ≤ (2-limitQ η U)*P Y j n +
      η*label t * dot (commonTangent (live L U) t) (u (Y (J j n))-U) := by
    linarith only [hN,hs,mul_le_mul_of_nonneg_left hT he.le,mul_lt_mul_of_pos_right hcur hP]
  change P Y j n - theta η U t * ((2-limitQ η U)*P Y j n +
      η*label t * dot (commonTangent (live L U) t) (u (Y (J j n))-U)) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hi hθ.le]

#print axioms Opp.Wexit
end MAIS.CoinLine.Parity.Sparse
end

/-! The unequal neutral case of OPPOSITE-PROJECTIONS §4 on the
physical law, combined with the separate integer double-neutral exclusion. -/

noncomputable section
namespace MAIS.CoinLine.Parity.Sparse
open Mixed Filter SingleTail MeasureTheory
open scoped Topology Classical
attribute [local irreducible] live
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
variable {η : ℝ} {Y : ℕ → State} {U : Hidden} {t : Site} {j : ℕ}

attribute [local instance] netHaar

theorem Opp.paired_word (h : Opp η Y U t) (e : Phase Y U t j)
    (hF : 0 ≤ SingleTail.exponent η U (live L U))
    (hG : 0 ≤ SingleTail.exponent η U (insert t (live L U)))
    {A B : Finset Site} (hA : 0 < SingleTail.exponent η U A)
    (hB : SingleTail.exponent η U B = 0)
    (hAB : ∀ n, M Y j n = A ∨ M Y j n = B) :
    ∃ s : ℕ → Bool, (∀ N, Rare (fun n => s (N+n))) ∧
      ∀ᶠ n in atTop, live L (u (Y (j+2*n))) = (if s n then A else B) ∧
        live L (u (Y (j+2*n+1))) = (if s n then A else B) := by
  let s := fun n => decide (M Y j n = A)
  have hs (n : ℕ) : s n = true ↔ M Y j n = A := decide_eq_true_iff
  have hm (n : ℕ) : M Y j n = if s n then A else B := by
    split
    · exact (hs n).mp ‹_›
    · exact (hAB n).resolve_left (mt (hs n).mpr ‹_›)
  have hr : Tendsto (fun n => (W η Y U t j (n+1)-W η Y U t j n)/P Y j n -
      (if s n then coeff η U t * SingleTail.exponent η U A else 0)) atTop (𝓝 0) := by
    refine (h.Wdrift e).congr' (.of_forall fun n => ?_)
    unfold ell
    rw [hm]
    cases hv : s n <;> simp [hB,hv]
  obtain ⟨d,hd,hx⟩ := h.Wexit e
  refine ⟨s,projection_rare (mul_pos h.coeff_pos hA) hd
    ((h.Wfloor e hF hG).mono fun n hn => ⟨h.Ppos j n,hn⟩) (h.Wlim j) ?_ hr,?_⟩
  · filter_upwards [hx] with n hn hi hj
    apply hn
    intro he
    have hu := (hs (n+1)).mpr (he.symm.trans ((hs n).mp hi))
    exact Bool.false_ne_true (hj.symm.trans hu)
  · exact .of_forall fun n => ⟨hm n,(e.same n).trans (hm n)⟩

theorem opposite_lower_negative (he : 0 < η) (he' : η ≤ ηA) :
    ∀ᵐ S : State ∂volume, ∀ U, VisibleEnd η S U → energy (unpack S) ≤ 47/η →
    ∀ t : Site, g U t = 0 → (∀ i, i ≠ t → g U i ≠ 0) →
      label t * normal (live L U) t < 0 → 0 < label t * normal (insert t (live L U)) t →
      SingleTail.exponent η U (live L U) < 0 ∨
      SingleTail.exponent η U (insert t (live L U)) < 0 := by
  filter_upwards [no_sparse_pair η] with S hs U hv hE t ht huniq ho hi
  by_contra! hn
  obtain ⟨hF,hG⟩ := hn
  have hnc := Neutral.visible_no_double_neutral he hv hE ht huniq
  have hneg := single_exponent hv ht huniq
  obtain ⟨hy,ha0,_,ha,hu⟩ := hv.1
  have hql : η/2<limitQ η U-1 := by
    have hsmall : ηA/2<1/((256:ℝ)*L^2) := by norm_num [ηA,L]
    linarith only [he',hsmall,hv.2.2.2.2.2.1]
  have hqu : limitQ η U<2 := by linarith only [hv.2.2.2.2.2.2.1]
  have hH := tangent_nonzero (live L U) t (no_parallel_strict_top ht (hv.2.2.2.2.2.2.2.2 hE))
  let Y := fun n => Z η n S
  have h : Opp η Y U t :=
    ⟨he,he',hy,ha0,ha,hu,hv.2.1,hql,hqu,hv.2.2.1,ht,huniq,hH,ho,hi⟩
  obtain ⟨j,e⟩ := h.phase
  let T : State := fun _ => (0,U)
  have hl : Tendsto Y atTop (𝓝 T) := by
    apply tendsto_pi_nhds.mpr
    intro i
    rw [Subsingleton.elim i (0:Fin 1)]
    exact ha.prodMk_nhds hu
  have nh (A B : Finset Site) (hp : 0 < SingleTail.exponent η U A)
      (hz : SingleTail.exponent η U B = 0) (ha : Frozen.Admits A U) (hb : Frozen.Admits B U)
      (hm : ∀ n, M Y j n = A ∨ M Y j n = B) : False := by
    refine hs j (fun i => if i then A else B) T hl rfl hv.2.2.1 hqu
      (fun i => ?_) (fun i => ?_) (h.paired_word e hF hG hp hz hm)
    · cases i
      · exact hb
      · exact ha
    · cases i
      · exact hz.ge
      · exact hp.le
  rcases hneg with hneg|hneg
  · have hz := le_antisymm hneg hF
    exact nh _ _ (lt_of_le_of_ne hG (fun heq => hnc ⟨hz,heq.symm⟩)) hz
      (admits_insert_tie ht) (admits_live U) (fun n => (e.which n).symm)
  · have hz := le_antisymm hneg hG
    exact nh _ _ (lt_of_le_of_ne hF (fun heq => hnc ⟨heq.symm,hz⟩)) hz
      (admits_live U) (admits_insert_tie ht) e.which
#print axioms opposite_lower_negative
end MAIS.CoinLine.Parity.Sparse
end

