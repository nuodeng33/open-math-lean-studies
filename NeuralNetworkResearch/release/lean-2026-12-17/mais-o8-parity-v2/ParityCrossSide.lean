import ParityCrossForms
/-! Actual regulated scalar inequalities on a changing two-mask word. -/

noncomputable section
namespace MAIS.CoinLine.Parity.Sparse
open Mixed Filter SingleTail MeasureTheory
open scoped Topology Classical
attribute [local irreducible] live
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
variable {η : ℝ} {Y : ℕ → State} {U : Hidden} {t : Site} {j : ℕ}

variable {A B : Finset Site}

structure OrderSide (η : ℝ) (U : Hidden) (t : Site) (A B : Finset Site) : Prop where
  which : (A=live L U ∧ B=insert t (live L U)) ∨ (B=live L U ∧ A=insert t (live L U))
  l : SingleTail.exponent η U A < 0
  hupp : 0 ≤ SingleTail.exponent η U B
  pos : 0 < crossCoeff η U B A

theorem OrderSide.ne (s : OrderSide η U t A B) : A ≠ B := by
  rintro rfl
  exact s.l.not_ge s.hupp

theorem OrderSide.alts (s : OrderSide η U t A B) (e : Phase Y U t j) (n : ℕ) :
    M Y j n = A ∨ M Y j n = B := by
  rcases s.which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact e.which n
  · exact (e.which n).symm

theorem Opp.sign_wall (h : Opp η Y U t) (e : Phase Y U t j) (n : ℕ) :
    0 ≤ wall Y t j n / slope t (M Y j n) := by
  rw [e.masks]
  split
  next hp => exact div_nonneg hp.le h.hi.le
  next hn => exact div_nonneg_of_nonpos (le_of_not_gt hn) h.ho.le

theorem Opp.slope_ratio (h : Opp η Y U t) (s : OrderSide η U t A B) :
    slope t A ≠ 0 ∧ slope t B ≠ 0 ∧ slope t B / slope t A < 0 := by
  rcases s.which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨h.ho.ne,h.hi.ne',div_neg_of_pos_of_neg h.hi h.ho⟩
  · exact ⟨h.hi.ne',h.ho.ne,div_neg_of_neg_of_pos h.ho h.hi⟩

theorem Opp.exit_ratio (h : Opp η Y U t) (e : Phase Y U t j) (s : OrderSide η U t A B)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, M Y j n ≠ M Y j (n+1) → D Y j n ≤ ε * P Y j n := by
  have h1 (I : Finset Site) (hi : slope t I ≠ 0) :
      ∀ᶠ n in atTop, M Y j n = I → wall Y t j (n+1) / slope t I ≤ 0 →
        D Y j n ≤ ε * P Y j n := by
    have he := h.he
    have hc := (h.wall_drift e).div_const (slope t I)
    rw [zero_div] at hc
    filter_upwards [hc.eventually (lt_mem_nhds (neg_lt_zero.mpr (mul_pos he hε)))] with n hn hM hw
    have hp := h.sign_wall e n
    rw [hM] at hp
    simp only [hM] at hn
    rw [div_right_comm,lt_div_iff₀ (h.Ppos j n),sub_div,sub_div,
      mul_right_comm η,mul_div_cancel_right₀ _ hi] at hn
    apply le_of_mul_le_mul_left _ he
    linarith only [hn,hp,hw]
  obtain ⟨ha,hb,hl⟩ := h.slope_ratio s
  have hk : slope t A / slope t B < 0 := by
    rw [←inv_div]
    exact inv_lt_zero.mpr hl
  filter_upwards [h1 A ha,h1 B hb] with n hn hm hsw
  have hx := h.sign_wall e (n+1)
  rcases s.alts e n with hA|hB
  · have hnB := (s.alts e (n+1)).resolve_left (fun eq => hsw (hA.trans eq.symm))
    rw [hnB] at hx
    apply hn hA
    simpa only [div_mul_div_cancel₀ hb] using mul_nonpos_of_nonneg_of_nonpos hx hl.le
  · have hnA := (s.alts e (n+1)).resolve_right (fun eq => hsw (hB.trans eq.symm))
    rw [hnA] at hx
    apply hm hB
    simpa only [div_mul_div_cancel₀ ha] using mul_nonpos_of_nonneg_of_nonpos hx hk.le

theorem Opp.arrive (h : Opp η Y U t) (e : Phase Y U t j) (s : OrderSide η U t A B) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n in atTop, M Y j n=A → M Y j (n+1)=B →
      D Y j (n+1) ≤ -γ * P Y j (n+1) := by
  let k := 2-limitQ η U
  let v := -(k * SingleTail.exponent η U A) / 4
  have hk : 0<k := sub_pos.mpr h.hqu
  have hv : 0<v := by unfold v; exact div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg hk s.l)) (by norm_num)
  obtain ⟨R,hR,hr⟩ := h.pairRatio j
  refine ⟨v/R,div_pos hv hR,?_⟩
  filter_upwards [hr,h.exit_ratio e s (div_pos hv s.pos),
    (h.plane_drift e B).eventually (gt_mem_nhds hv)] with n hr he hd hm hm'
  have hsw : M Y j n ≠ M Y j (n+1) := fun eq => s.ne (hm.symm.trans (eq.trans hm'))
  have hc := mul_le_mul_of_nonneg_left (he hsw) s.pos.le
  rw [←mul_assoc,mul_div_cancel₀ _ s.pos.ne'] at hc
  have hl := h.plane_le e n (show B=live L U ∨ B=insert t (live L U) by
    rw [←hm'];exact e.which _)
  have hn := h.plane_eq e (n+1)
  rw [hm'] at hn
  simp only [ell,hm,hn] at hd
  rw [sub_lt_iff_lt_add,div_lt_iff₀ (h.Ppos j n)] at hd
  have hr' := mul_le_mul_of_nonneg_left hr (div_pos hv hR).le
  rw [←mul_assoc,div_mul_cancel₀ _ hR.ne'] at hr'
  unfold v k at *
  linarith only [hr',hl,hc,hd,mul_pos hv (h.Ppos j n)]

theorem Opp.same_D (h : Opp η Y U t) (e : Phase Y U t j) (B : Finset Site)
    {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n in atTop, M Y j n=B → M Y j (n+1)=B →
      |D Y j (n+1)-crossCoeff η U B B * D Y j n -
        (2-limitQ η U)*SingleTail.exponent η U B * P Y j n| ≤ ε * P Y j n := by
  filter_upwards [((h.plane_drift e B).abs.eventually
    (by simpa only [abs_zero] using gt_mem_nhds he : ∀ᶠ x in 𝓝 |(0:ℝ)|, x<ε))] with n hd hB hB'
  have hu := h.plane_eq e n
  have hv := h.plane_eq e (n+1)
  rw [hB] at hu
  rw [hB'] at hv
  simp only [ell,hB,hu,hv] at hd
  apply abs_le.mpr
  rw [abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ (h.Ppos j n),div_lt_iff₀ (h.Ppos j n)] at hd
  constructor <;> linarith only [hd.1,hd.2]

theorem Opp.same_P (h : Opp η Y U t) (e : Phase Y U t j) (B : Finset Site)
    {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n in atTop, M Y j n=B →
      |P Y j (n+1)-(1+SingleTail.exponent η U B)*P Y j n -
        (2-limitQ η U)*D Y j n| ≤ ε * P Y j n := by
  filter_upwards [((h.Pdrift e).abs.eventually
    (by simpa only [abs_zero] using gt_mem_nhds he : ∀ᶠ x in 𝓝 |(0:ℝ)|, x<ε))] with n hd hB
  simp only [ell,hB] at hd
  apply abs_le.mpr
  rw [abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ (h.Ppos j n),div_lt_iff₀ (h.Ppos j n)] at hd
  constructor <;> linarith only [hd.1,hd.2]

#print axioms Opp.exit_ratio
#print axioms Opp.arrive
#print axioms Opp.same_D
#print axioms Opp.same_P
end MAIS.CoinLine.Parity.Sparse
end

/-! A strict negative margin on the upper side, except possibly at a
last pair which has a preceding pair on that side. No bound on run
lengths is used. -/

noncomputable section
namespace MAIS.CoinLine.Parity.Sparse
open Mixed Filter SingleTail MeasureTheory
open scoped Topology Classical
attribute [local irreducible] live
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
variable {η : ℝ} {Y : ℕ → State} {U : Hidden} {t : Site} {j : ℕ}

variable {A B : Finset Site}


def ReturnsAB (Y : ℕ → State) (j : ℕ) (A B : Finset Site) :=
  ∀ N, ∃ n, N ≤ n ∧ M Y j n = A ∧ M Y j (n+1) = B

theorem OrderSide.recurrent (s : OrderSide η U t A B) (e : Phase Y U t j)
    (hf : ¬∃ I, ∀ᶠ n in atTop, live L (u (Y n)) = I) : ReturnsAB Y j A B := by
  have nf (I : Finset Site) : ¬ ∀ᶠ n in atTop, M Y j n = I := by
    intro hi
    obtain ⟨N,hN⟩ := eventually_atTop.mp hi
    apply hf
    refine ⟨I,?_⟩
    filter_upwards [eventually_ge_atTop (j+2*N)] with n hn
    let k := (n-j)/2
    have hk : N ≤ k := by unfold k;omega
    rcases show n=J j k ∨ n=J j k+1 by unfold J k;omega with h|h
    · rw [h];exact hN _ hk
    · rw [h];exact (e.same k).trans (hN _ hk)
  intro N
  by_contra h0
  apply nf B
  filter_upwards [eventually_ge_atTop N] with n hn
  apply (s.alts e n).resolve_left
  intro ha
  apply nf A
  refine eventually_atTop.mpr ⟨n,?_⟩
  intro m hm
  induction m,hm using Nat.le_induction with
  | base => exact ha
  | succ m hm ih => exact (s.alts e _).resolve_right fun hB => h0 ⟨m,hn.trans hm,ih,hB⟩

theorem self_coeff (η : ℝ) (U : Hidden) (B : Finset Site) :
    1+(2-limitQ η U)^2 ≤ crossCoeff η U B B := by
  rw [crossCoeff,dot_size]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (by unfold size;positivity))

theorem Opp.stay_strict (h : Opp η Y U t) (e : Phase Y U t j) (s : OrderSide η U t A B)
    (w : ReturnsAB Y j A B) (hu : 0 < SingleTail.exponent η U B) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n in atTop, M Y j n = B → M Y j (n+1) = B →
      D Y j n ≤ -γ * P Y j n := by
  let d := (2-limitQ η U)*SingleTail.exponent η U B/4
  let c := crossCoeff η U B B
  obtain ⟨R,hR,hr⟩ := h.pairRatio j
  have hd : 0<d := div_pos (mul_pos (sub_pos.mpr h.hqu) hu) (by norm_num)
  have hc : 0<c := lt_of_lt_of_le (by positivity) (self_coeff η U B)
  let a := d/R
  have ha : 0<a := div_pos hd hR
  have hR' : a*R=d := div_mul_cancel₀ _ hR.ne'
  have step : ∀ᶠ n in atTop, M Y j n = B → M Y j (n+1) = B →
      -d/c * P Y j n ≤ D Y j n → a*P Y j (n+1) < D Y j (n+1) := by
    filter_upwards [hr,h.same_D e B hd] with n hb hD h0 h1 ht
    have h1' := mul_le_mul_of_nonneg_left hb ha.le
    rw [←mul_assoc,hR'] at h1'
    have h2 := mul_le_mul_of_nonneg_left ht hc.le
    rw [←mul_assoc,mul_div_cancel₀ _ hc.ne'] at h2
    have h3 := (abs_le.mp (hD h0 h1)).1
    have h4 : (2-limitQ η U)*SingleTail.exponent η U B=4*d := by unfold d;ring
    rw [h4] at h3
    change -d * P Y j n ≤ crossCoeff η U B B * D Y j n at h2
    linarith only [h1',h2,h3,mul_pos hd (h.Ppos j n)]
  obtain ⟨N,hN⟩ := eventually_atTop.mp (step.and (h.exit_ratio e s ha))
  refine ⟨d/c,div_pos hd hc,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn h0 h1
  by_contra! hg
  rw [←neg_div] at hg
  have stay (m : ℕ) (hm : n+1 ≤ m) : M Y j m=B ∧ a*P Y j m < D Y j m := by
    induction m,hm using Nat.le_induction with
    | base => exact ⟨h1,(hN n hn).1 h0 h1 hg.le⟩
    | succ m hm ih =>
      have hm' : N≤m := by omega
      have he : M Y j m=M Y j (m+1) := by
        by_contra hne
        exact ih.2.not_ge ((hN m hm').2 hne)
      have hs : -d/c * P Y j m < 0 := mul_neg_of_neg_of_pos
        (div_neg_of_neg_of_pos (neg_lt_zero.mpr hd) hc) (h.Ppos j m)
      exact ⟨he.symm.trans ih.1,(hN m hm').1 ih.1 (he.symm.trans ih.1)
        (hs.le.trans ((mul_pos ha (h.Ppos j m)).le.trans ih.2.le))⟩
  obtain ⟨m,hm,hA,_⟩ := w (n+1)
  exact s.ne (hA.symm.trans (stay m hm).1)

theorem Opp.stay_zero (h : Opp η Y U t) (e : Phase Y U t j) (s : OrderSide η U t A B)
    (w : ReturnsAB Y j A B) (hu : SingleTail.exponent η U B=0) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n in atTop, M Y j n = B → D Y j n ≤ -γ * P Y j n := by
  obtain ⟨g,hg,hA⟩ := h.arrive e s
  let k := 2-limitQ η U
  have hk : 0<k := sub_pos.mpr h.hqu
  have hk2 : 0<k^2 := by positivity
  have hc := self_coeff η U B
  have hc' : 1+k^2 ≤ crossCoeff η U B B := hc
  have hgl : 0<g*k^2/4 := by positivity
  have hkl : 0<k^2/4 := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (hA.and ((h.same_D e B hgl).and (h.same_P e B hkl)))
  obtain ⟨n,hn,hnA,hnB⟩ := w N
  refine ⟨g,hg,eventually_atTop.mpr ⟨n+1,?_⟩⟩
  intro m hm
  induction m,hm using Nat.le_induction with
  | base => exact fun _ => (hN n hn).1 hnA hnB
  | succ m hm ih =>
    intro hB
    obtain ⟨he,hD,hP⟩ := hN m (by omega)
    rcases s.alts e m with h0|h0
    · exact he h0 hB
    have h1 := (abs_le.mp (hD h0 hB)).2
    have h2 := (abs_le.mp (hP h0)).2
    rw [hu] at h1 h2
    have hi := ih h0
    have hneg : D Y j m ≤ 0 := hi.trans (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hg.le) (h.Ppos j m).le)
    have h3 := mul_le_mul_of_nonpos_right hc' hneg
    have h4 := mul_le_mul_of_nonneg_left hi (show 0 ≤ 1+k^2 by positivity)
    have h5 : (2-limitQ η U)*D Y j m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk.le hneg
    linarith only [h1,mul_le_mul_of_nonneg_left h2 hg.le,h3,h4,mul_nonpos_of_nonneg_of_nonpos hg.le h5,
      mul_pos (mul_pos hg hk2) (h.Ppos j m)]

#print axioms Opp.stay_strict
#print axioms Opp.stay_zero
end MAIS.CoinLine.Parity.Sparse
end

