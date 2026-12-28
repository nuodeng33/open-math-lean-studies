import DoublePlane

/-! Upper bounds without choosing a global frame.
The target at tolerance b is shortened by b along its own ray. The
full root set remains continuous across collisions. Above the saddle
there is also a continuous single root of the shortened target. -/
noncomputable section
open Set Filter Topology RootPassage
open scoped unitInterval Classical
namespace DoublePlane

private theorem pair_bound (p : Base) : ‖X p‖ ^ 2 + ‖Y p‖ ^ 2 ≤ 1 := by
  have h := p.property.1
  unfold X Y
  nlinarith [sq_nonneg ‖p.val.2.2.1‖]

private theorem triangle_bound (p : Base) :
    ‖P p‖ ≤ ‖X p‖ ^ 3 + (3:ℝ)/4 * ‖Y p‖ ^ 3 := by
  unfold P
  apply le_trans (norm_add_le _ _)
  rw [norm_pow, norm_mul, norm_pow]
  norm_num

theorem bound (p : Base) : ‖P p‖ ≤ 1 := by
  have h := pair_bound p
  have hx : ‖X p‖ ≤ 1 := by nlinarith [sq_nonneg ‖Y p‖]
  have hy : ‖Y p‖ ≤ 1 := by nlinarith [sq_nonneg ‖X p‖]
  apply le_trans (triangle_bound p)
  nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg ‖X p‖),
    mul_le_mul_of_nonneg_left hy (sq_nonneg ‖Y p‖), sq_nonneg ‖Y p‖]

def shorten (b : ℝ) (z : ℂ) : ℂ :=
  if b < ‖z‖ then ((1 - b/‖z‖ : ℝ) : ℂ) * z else 0

theorem shorten_norm {b : ℝ} (h : 0 ≤ b) (z : ℂ) :
    ‖shorten b z‖ = max (‖z‖ - b) 0 := by
  unfold shorten
  split
  next hb =>
    have hpos := h.trans_lt hb
    have hr : 0 ≤ 1 - b/‖z‖ := sub_nonneg.mpr ((div_le_iff₀ hpos).mpr (by simpa using hb.le))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, sub_mul,
      div_mul_cancel₀ _ hpos.ne', one_mul, max_eq_left (sub_nonneg.mpr hb.le)]
  next hb => rw [norm_zero, max_eq_right (sub_nonpos.mpr (le_of_not_gt hb))]

theorem shorten_price {b : ℝ} (h : 0 ≤ b) (z : ℂ) :
    ‖shorten b z - z‖ ≤ b := by
  unfold shorten
  split
  next hb =>
    have hpos := h.trans_lt hb
    rw [Complex.ofReal_sub,Complex.ofReal_one,sub_mul,one_mul,sub_right_comm,
      sub_self,zero_sub,norm_neg,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg h hpos.le),div_mul_cancel₀ _ hpos.ne']
  next hb => simpa using le_of_not_gt hb

variable {s t : ℝ}

private theorem price_cont (s t : ℝ) : Continuous (price s t) := by
  unfold price
  fun_prop

def target (s t : ℝ) (x : Base × I) := shorten (price s t x.2) (P x.1)

private theorem target_norm (hs : 0 ≤ s) (hst : s ≤ t) :
    Continuous (fun x : Base × I => ‖target s t x‖) := by
  have he : (fun x : Base × I => ‖target s t x‖) =
      fun x : Base × I => max (‖P x.1‖ - price s t x.2) 0 :=
    funext (fun x => shorten_norm (hs.trans (price_range hst x.2).1) (P x.1))
  rw [he]
  exact ((cont_P.comp continuous_fst).norm.sub ((price_cont s t).comp continuous_snd)).sup
    continuous_const

private theorem via_zero {T : Type} [TopologicalSpace T] {f : T → ℂ}
    (hf : Continuous (fun x => ‖f x‖)) {x : T} (hz : f x = 0) : ContinuousAt f x := by
  unfold ContinuousAt
  rw [hz, tendsto_zero_iff_norm_tendsto_zero]
  have h := hf.tendsto x
  simpa only [hz,norm_zero] using h

theorem target_cont (hs : 0 ≤ s) (hst : s ≤ t) : Continuous (target s t) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hp : Continuous (fun x : Base × I => P x.1) := cont_P.comp continuous_fst
  have hb : Continuous (fun x : Base × I => price s t x.2) := (price_cont s t).comp continuous_snd
  by_cases hc : price s t x.2 < ‖P x.1‖
  · have hn := ((hs.trans (price_range hst x.2).1).trans_lt hc).ne'
    have hr := (continuousAt_const (y := (1:ℝ))).sub
      (hb.continuousAt.div hp.norm.continuousAt hn)
    refine ((Complex.continuous_ofReal.continuousAt.comp hr).mul
      hp.continuousAt).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt hb hp.norm).mem_nhds hc] with y hy
    exact ite_eq_left hy
  · exact via_zero (target_norm hs hst) (ite_eq_right hc)

theorem target_rotate (s t : ℝ) {p q : Base} {a : ℂ} (ha : ‖a‖ = 1)
    (h : q.val = rotate a p.val) (v : I) :
    target s t (q,v) = a^3 * target s t (p,v) := by
  simp only [target,shorten,rotates_P h,norm_mul,norm_pow,ha,one_pow,one_mul]
  split <;> ring

private theorem equiv_roots (s t : ℝ) :
    Respects (fun x => Polynomial.nthRootsFinset 3 (target s t x)) := by
  intro p q a ha h v
  have hn : a ≠ 0 := by intro h₀; simp [h₀] at ha
  ext z
  rw [Finset.mem_image, Polynomial.mem_nthRootsFinset (by decide : 0 < 3),
    target_rotate s t ha h v]
  constructor
  · intro hz
    refine ⟨z/a, (Polynomial.mem_nthRootsFinset (by decide : 0 < 3) _).mpr ?_,
      mul_div_cancel₀ _ hn⟩
    rw [div_pow,hz,mul_div_cancel_left₀ _ (pow_ne_zero 3 hn)]
  · rintro ⟨w,hw,rfl⟩
    rw [mul_pow,(Polynomial.mem_nthRootsFinset (by decide : 0 < 3) _).mp hw]

theorem full_choice (hs : 0 ≤ s) (hst : s ≤ t) {n : ℕ}
    (hn : 3 ≤ n ∨ (1 ≤ t ∧ 1 ≤ n)) : Serves s t n := by
  have hne (x : Base × I) : (Polynomial.nthRootsFinset 3 (target s t x)).Nonempty := by
    obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (target s t x) (by decide : 0 < 3)
    exact ⟨w,(Polynomial.mem_nthRootsFinset (by decide : 0 < 3) _).mpr hw⟩
  refine ⟨fun x => Polynomial.nthRootsFinset 3 (target s t x),
    (stable_iff_hausdorff hne).mp ((roots_stable (by decide : 0 < 3)).comp
      (target_cont hs hst)), equiv_roots s t, hne, ?_, ?_⟩
  · intro x z hz
    rw [(Polynomial.mem_nthRootsFinset (by decide : 0 < 3) _).mp hz]
    exact shorten_price (hs.trans (price_range hst x.2).1) _
  · intro p
    rcases hn with hn | ⟨ht,hn⟩
    · exact (roots_card _ _).trans hn
    apply le_trans _ hn
    have hz : target s t (p,1) = 0 := by
      change shorten (price s t 1) (P p) = 0
      rw [price_one]
      exact ite_eq_right (not_lt.mpr ((bound p).trans ht))
    change (Polynomial.nthRootsFinset 3 (target s t (p,1))).card ≤ 1
    rw [hz,Finset.card_le_one]
    intro a ha b hb
    simp only [Polynomial.mem_nthRootsFinset (by decide : 0 < 3),
      pow_eq_zero_iff (by decide : (3:ℕ) ≠ 0)] at ha hb
    exact ha.trans hb.symm

private def cubert (x : ℝ) : ℂ := ((x ^ ((3:ℝ)⁻¹) : ℝ) : ℂ)

private theorem cubert_pow {x : ℝ} (hx : 0 ≤ x) : (cubert x)^3 = (x : ℂ) := by
  unfold cubert
  rw [← Complex.ofReal_pow]
  have h := Real.rpow_inv_natCast_pow hx (by decide : (3:ℕ) ≠ 0)
  simpa only [Nat.cast_ofNat] using congrArg Complex.ofReal h

private def seed (p : Base) : ℂ :=
  if 3/5 < ‖X p‖ then X p else cubert (3/4) * Y p

private theorem ysmall {p : Base} (hx : 3/5 ≤ ‖X p‖) : ‖Y p‖ ≤ 4/5 := by
  nlinarith [pair_bound p]

private theorem seed_close {p : Base} (h : 3/5 < ‖P p‖) :
    ‖(seed p)^3 - P p‖ < ‖P p‖ := by
  refine lt_trans ?_ h
  unfold seed P
  split
  next hx =>
    rw [sub_add_cancel_left,norm_neg,norm_mul,norm_pow]
    norm_num
    linarith [pow_le_pow_left₀ (norm_nonneg _) (ysmall hx.le) 3]
  next hx =>
    rw [mul_pow, cubert_pow (by norm_num)]
    norm_num
    linarith [pow_le_pow_left₀ (norm_nonneg _) (le_of_not_gt hx) 3]

private theorem seed_cont {p : Base} (h : 3/5 < ‖P p‖) : ContinuousAt seed p := by
  rcases lt_trichotomy (3/5) ‖X p‖ with hx | hx | hx
  · refine cont_X.continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (continuous_const (y := (3:ℝ)/5)) cont_X.norm).mem_nhds hx] with q hq
    exact ite_eq_left hq
  · have hb := triangle_bound p
    have hy := ysmall hx.le
    rw [← hx] at hb
    linarith [pow_le_pow_left₀ (norm_nonneg _) hy 3]
  · refine ((continuous_const (y := cubert (3/4))).mul cont_Y).continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt cont_X.norm (continuous_const (y := (3:ℝ)/5))).mem_nhds hx] with q hq
    exact ite_eq_right (not_lt.mpr (le_of_lt hq))

private theorem seed_rotate {p q : Base} {a : ℂ} (ha : ‖a‖ = 1)
    (h : q.val = rotate a p.val) : seed q = a * seed p := by
  simp only [seed, X, Y, h, rotate, norm_mul, ha, one_mul]
  split <;> ring

private def chosen (p : Base) := corrected 3 (P p) (seed p)

private theorem chosen_cont {p : Base} (h : 3/5 < ‖P p‖) : ContinuousAt chosen p := by
  have hpair : ContinuousAt (fun x : Base => (x, seed x)) p :=
    continuousAt_id.prodMk_nhds (seed_cont h)
  exact (corrected_cont cont_P (seed_close h)).comp (f := fun x : Base => (x,seed x)) hpair

private theorem chosen_rotate {p q : Base} {a : ℂ} (ha : ‖a‖ = 1)
    (h : q.val = rotate a p.val) : chosen q = a * chosen p := by
  have h₀ : a ≠ 0 := by intro h₁; simp [h₁] at ha
  rw [chosen,chosen,rotates_P h,seed_rotate ha h,corrected,corrected,
    mul_pow,mul_div_mul_left _ _ (pow_ne_zero 3 h₀)]
  ring

def pick (s t : ℝ) (x : Base × I) : ℂ :=
  if price s t x.2 < ‖P x.1‖ then cubert (1 - price s t x.2/‖P x.1‖) * chosen x.1 else 0

theorem pick_pow (hs : 3/5 ≤ s) (hst : s ≤ t) (x : Base × I) :
    pick s t x ^ 3 = target s t x := by
  unfold pick target shorten
  split
  next h =>
    have hp := (hs.trans (price_range hst x.2).1).trans_lt h
    have hpos : 0 < ‖P x.1‖ := lt_trans (by norm_num) hp
    have hr : 0 ≤ 1 - price s t x.2 / ‖P x.1‖ :=
      sub_nonneg.mpr ((div_le_iff₀ hpos).mpr (by simpa using h.le))
    rw [mul_pow, cubert_pow hr, chosen, corrected_pow (by decide : 0 < 3) (seed_close hp)]
  next => exact zero_pow (by decide : (3:ℕ) ≠ 0)

private theorem pick_norm (hs : 3/5 ≤ s) (hst : s ≤ t) :
    Continuous (fun x => ‖pick s t x‖) := by
  have he : (fun x => ‖pick s t x‖) =
      fun x => ‖target s t x‖ ^ ((3:ℝ)⁻¹) := by
    funext x
    apply (pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _) (by decide : (3:ℕ) ≠ 0)).mp
    rw [← norm_pow,pick_pow hs hst]
    simpa only [Nat.cast_ofNat] using
      (Real.rpow_inv_natCast_pow (norm_nonneg (target s t x)) (by decide : (3:ℕ) ≠ 0)).symm
  rw [he]
  exact (Real.continuous_rpow_const (by positivity)).comp
    (target_norm (by linarith) hst)

theorem pick_cont (hs : 3/5 ≤ s) (hst : s ≤ t) : Continuous (pick s t) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hp : Continuous (fun x : Base × I => P x.1) := cont_P.comp continuous_fst
  have hb : Continuous (fun x : Base × I => price s t x.2) := (price_cont s t).comp continuous_snd
  by_cases hc : price s t x.2 < ‖P x.1‖
  · have h := (hs.trans (price_range hst x.2).1).trans_lt hc
    have hn : ‖P x.1‖ ≠ 0 := (lt_trans (by norm_num : (0:ℝ) < 3/5) h).ne'
    have hr := (continuousAt_const (y := (1:ℝ))).sub
      (hb.continuousAt.div hp.norm.continuousAt hn)
    have hroot := Complex.continuous_ofReal.continuousAt.comp
      (hr.rpow_const (p := (3:ℝ)⁻¹) (Or.inr (by positivity)))
    have hch : ContinuousAt (fun y : Base × I => chosen y.1) x :=
      (chosen_cont h).comp (f := Prod.fst) continuousAt_fst
    refine (hroot.mul hch).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt hb hp.norm).mem_nhds hc] with y hy
    exact ite_eq_left hy
  · exact via_zero (pick_norm hs hst) (ite_eq_right hc)

theorem pick_rotate (s t : ℝ) {p q : Base} {a : ℂ} (ha : ‖a‖ = 1)
    (h : q.val = rotate a p.val) (v : I) :
    pick s t (q,v) = a * pick s t (p,v) := by
  simp only [pick,rotates_P h,chosen_rotate ha h,norm_mul,norm_pow,ha,one_pow,one_mul]
  split <;> ring

theorem one_choice (hs : 3/5 ≤ s) (hst : s ≤ t) {n : ℕ} (hn : 1 ≤ n) : Serves s t n := by
  have hne (x : Base × I) : ({pick s t x} : Finset ℂ).Nonempty :=
    Finset.singleton_nonempty _
  refine ⟨fun x => {pick s t x}, (stable_iff_hausdorff hne).mp
    (singleton_stable (pick_cont hs hst)), ?_, hne, ?_, ?_⟩
  · intro p q a ha h v
    simp only [Finset.image_singleton, pick_rotate s t ha h v]
  · intro x z hz
    rw [Finset.mem_singleton] at hz
    rw [hz,pick_pow hs hst]
    exact shorten_price ((show 0 ≤ s by linarith).trans (price_range hst x.2).1) _
  · intro p
    simpa only [Finset.card_singleton] using hn

end DoublePlane
