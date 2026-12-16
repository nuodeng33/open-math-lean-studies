import ParityCrossSide
/-! A two-plane potential replaces the run-length summation in
OPPOSITE-PROJECTIONS §3. For the lower mask, subtract its gate drift
exactly; the remaining loss is δ times its negative exponent. -/

noncomputable section
namespace MAIS.CoinLine.Parity.Sparse
open Mixed Filter SingleTail MeasureTheory
open scoped Topology Classical
attribute [local irreducible] live
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
variable {η : ℝ} {Y : ℕ → State} {U : Hidden} {t : Site} {j : ℕ}

variable {A B : Finset Site}


def slopeFactor (η : ℝ) (U : Hidden) (t : Site) (A I : Finset Site) :=
  (2-limitQ η U)*(1-slope t I/slope t A)

def Fpot (η : ℝ) (U : Hidden) (t : Site) (j : ℕ) (Y : ℕ → State) (A : Finset Site)
    (δ : ℝ) (n : ℕ) :=
  P Y j n - (1-δ)/coeff η U t * W η Y U t j n -
    (2-limitQ η U)/η * (wall Y t j n / slope t A)

theorem Opp.Flim (h : Opp η Y U t) (j : ℕ) (A : Finset Site) (δ : ℝ) :
    Tendsto (Fpot η U t j Y A δ) atTop (𝓝 0) := by
  have hz : Tendsto (wall Y t j) atTop (𝓝 0) := by
    simpa only [h.ht] using ((g_limit h.hu t).comp (J_tendsto j))
  simpa only [zero_div,mul_zero,sub_zero] using
    ((h.Plim j).sub ((h.Wlim j).const_mul ((1-δ)/coeff η U t))).sub
      ((hz.div_const (slope t A)).const_mul ((2-limitQ η U)/η))

theorem Opp.Fdrift (h : Opp η Y U t) (e : Phase Y U t j) (s : OrderSide η U t A B) (δ : ℝ) :
    Tendsto (fun n =>
      (Fpot η U t j Y A δ (n+1) - Fpot η U t j Y A δ n -
        slopeFactor η U t A (M Y j n) * D Y j n) / P Y j n -
      δ * ell η Y U j n) atTop (𝓝 0) := by
  have hl := ((h.Pdrift e).sub ((h.Wdrift e).const_mul ((1-δ)/coeff η U t))).sub
    (((h.wall_drift e).div_const (slope t A)).const_mul ((2-limitQ η U)/η))
  simp only [zero_div,mul_zero,sub_zero] at hl
  refine hl.congr' (.of_forall fun n => ?_)
  have ha := (h.slope_ratio s).1
  have hp := h.Ppos j n
  have he := h.he
  have hc := h.coeff_pos
  simp only [Fpot,slopeFactor]
  field_simp
  ring

theorem Opp.negative_at_lower_exit (h : Opp η Y U t) (e : Phase Y U t j)
    (s : OrderSide η U t A B) {δ : ℝ} (hd : 0 < δ)
    (hδ : δ ≤ theta η U t * (2-limitQ η U)/4) :
    ∀ᶠ n in atTop, M Y j n = A → M Y j (n+1) = B → Fpot η U t j Y A δ n < 0 := by
  have ht := h.theta_pos
  have hc := h.coeff_pos
  have hk := sub_pos.mpr h.hqu
  have hs := hc
  unfold coeff at hs
  have hd' : 0 < 1-δ := by linarith only [hδ,hs]
  have hn : coeff η U t < (1-δ)*(1-theta η U t*((2-limitQ η U)/2)) := by
    unfold coeff
    linarith only [hδ,mul_pos ht hk,mul_pos hd (mul_pos ht hk)]
  filter_upwards [h.WD e,h.exit_ratio e s (show 0 < (2-limitQ η U)/4 by positivity)]
    with n h1 h2 ha hb
  have hp := h.Ppos j n
  have hz := h.sign_wall e n
  rw [ha] at hz
  have hh := mul_nonneg (div_nonneg hk.le h.he.le) hz
  have hD := h2 (fun eq => s.ne (ha.symm.trans (eq.trans hb)))
  have hw : (1-theta η U t*((2-limitQ η U)/2))*P Y j n ≤ W η Y U t j n := by
    linarith only [h1,mul_le_mul_of_nonneg_left hD ht.le]
  unfold Fpot
  have hx : P Y j n < (1-δ)/coeff η U t * W η Y U t j n := by
    rw [div_mul_eq_mul_div,lt_div_iff₀ hc]
    linarith only [mul_le_mul_of_nonneg_left hw hd'.le,mul_lt_mul_of_pos_right hn hp]
  linarith only [hx,hh]

theorem Opp.loss_potential (h : Opp η Y U t) (e : Phase Y U t j) (s : OrderSide η U t A B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ → ℝ, Tendsto T atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        (M Y j n = A → T (n+1) ≤ T n ∧ (M Y j (n+1) = B → T n < 0)) ∧
        (M Y j n = B → T (n+1) ≤ T n + slopeFactor η U t A B * D Y j n + ε*P Y j n) := by
  let f := SingleTail.exponent η U B
  have hk := sub_pos.mpr h.hqu
  have ht := h.theta_pos
  have hf : 0 ≤ f := s.hupp
  let δ := min (theta η U t * (2-limitQ η U)/4) (ε/(2*(1+f)))
  have hd : 0<δ := by unfold δ;positivity
  have hδ : δ ≤ theta η U t * (2-limitQ η U)/4 := min_le_left _ _
  have hl : 0 < -(δ*SingleTail.exponent η U A) := neg_pos.mpr (mul_neg_of_pos_of_neg hd s.l)
  have hh : 0 < ε-δ*SingleTail.exponent η U B := by
    have hx : δ ≤ ε/(2*(1+f)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at hx
    change 0 < ε-δ*f
    linarith only [hx,hd,hε]
  refine ⟨_,h.Flim j A δ,?_⟩
  filter_upwards [h.negative_at_lower_exit e s hd hδ,
    (h.Fdrift e s δ).eventually (gt_mem_nhds hl),
    (h.Fdrift e s δ).eventually (gt_mem_nhds hh)] with n hneg h1 h2
  have hg : slopeFactor η U t A A=0 := by simp [slopeFactor,(h.slope_ratio s).1]
  constructor
  · intro hA
    refine ⟨?_,hneg hA⟩
    simp only [ell,hA,hg,zero_mul,sub_zero] at h1
    rw [sub_lt_iff_lt_add,div_lt_iff₀ (h.Ppos j n)] at h1
    linarith only [h1]
  · intro hB
    simp only [ell,hB] at h2
    rw [sub_lt_iff_lt_add,div_lt_iff₀ (h.Ppos j n)] at h2
    linarith only [h2]

#print axioms Opp.loss_potential
end MAIS.CoinLine.Parity.Sparse
end

/-! Close all remaining opposite signs, including λ_upper = 0. On the
upper side charge only the final imbalance exception to the preceding
same-side pair. The credit is nonnegative, so a negative lower exit
contradicts convergence directly. -/

noncomputable section
namespace MAIS.CoinLine.Parity.Sparse
open Mixed Filter SingleTail MeasureTheory
open scoped Topology Classical
attribute [local irreducible] live
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
variable {η : ℝ} {Y : ℕ → State} {U : Hidden} {t : Site} {j : ℕ}

variable {A B : Finset Site}


theorem Opp.margin (h : Opp η Y U t) (e : Phase Y U t j) (s : OrderSide η U t A B)
    (w : ReturnsAB Y j A B) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n in atTop, M Y j n=B →
      (M Y j (n-1)=A ∨ M Y j (n+1)=B) → D Y j n ≤ -γ * P Y j n := by
  rcases s.hupp.eq_or_lt with hz|hp
  · obtain ⟨γ,hg,he⟩ := h.stay_zero e s w hz.symm
    exact ⟨γ,hg,he.mono fun n hn hB _ => hn hB⟩
  obtain ⟨c,hc,ha⟩ := h.arrive e s
  obtain ⟨d,hd,hu⟩ := h.stay_strict e s w hp
  have hshift : Tendsto (fun n : ℕ => n-1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b+1)] with n hn
    omega
  refine ⟨min c d,lt_min hc hd,?_⟩
  filter_upwards [hshift.eventually ha,hu,eventually_ge_atTop 1] with n hA hD hn hB hM
  rcases hM with h0|h0
  · have ht := hA h0
    rw [show n-1+1=n by omega] at ht
    exact (ht hB).trans (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left c d)) (h.Ppos j n).le)
  · exact (hD hB h0).trans (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right c d)) (h.Ppos j n).le)

theorem Opp.no_recurrence (h : Opp η Y U t) (e : Phase Y U t j)
    (s : OrderSide η U t A B) (w : ReturnsAB Y j A B) : False := by
  let C := slopeFactor η U t A B
  have hC : 0<C := mul_pos (sub_pos.mpr h.hqu)
    (sub_pos.mpr ((h.slope_ratio s).2.2.trans zero_lt_one))
  obtain ⟨R,hR,hr⟩ := h.pairRatio j
  obtain ⟨γ,hg,ha⟩ := h.margin e s w
  let ε := C*γ / (1+2*R)
  have hε : 0<ε := by unfold ε;positivity
  have hc : ε*(1+2*R)=C*γ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨T,hl,ht⟩ := h.loss_potential e s hε
  let credit (n : ℕ) := if M Y j (n-1)=B ∧ M Y j n=B then 2*ε*P Y j n else 0
  have hp (n : ℕ) : 0 ≤ credit n := by
    have hth := h.Ppos j n
    unfold credit
    split <;> positivity
  have he : ∀ᶠ n in atTop,
      T (n+1)+credit (n+1) ≤ T n+credit n ∧
      (M Y j n=A → M Y j (n+1)=B → T n+credit n < 0) := by
    filter_upwards [hr,ha,ht,h.exit_ratio e s (div_pos hε hC)] with n hR' hA hT hE
    have hzero : M Y j n = A → credit n=0 ∧ credit (n+1)=0 := by
      intro hn
      simp only [credit,Nat.add_sub_cancel,hn,s.ne,false_and,and_false,if_false,and_self]
    rcases s.alts e n with hm|hm
    · rw [(hzero hm).1,(hzero hm).2,add_zero,add_zero]
      exact ⟨(hT.1 hm).1,fun _ => (hT.1 hm).2⟩
    refine ⟨?_,fun eq => (s.ne (eq.symm.trans hm)).elim⟩
    have h1 : T (n+1) ≤ T n + C*D Y j n + ε*P Y j n := hT.2 hm
    have h2 := h.Ppos j n
    by_cases hk : M Y j (n-1)=A ∨ M Y j (n+1)=B
    · have h3 := mul_le_mul_of_nonneg_left (hA hm hk) hC.le
      have h4 : credit (n+1) ≤ 2*ε*(R*P Y j n) := by
        unfold credit
        split
        · exact mul_le_mul_of_nonneg_left hR' (by positivity)
        · positivity
      linarith only [h1,h3,h4,hp n,congrArg (fun v : ℝ => v*P Y j n) hc]
    · push_neg at hk
      have hz := (s.alts e (n-1)).resolve_left hk.1
      have h3 := mul_le_mul_of_nonneg_left (hE (fun eq => hk.2 (eq.symm.trans hm))) hC.le
      rw [←mul_assoc,mul_div_cancel₀ _ hC.ne'] at h3
      have h4 : credit (n+1)=0 := if_neg (fun hu => hk.2 hu.2)
      have h5 : credit n = 2*ε*P Y j n := if_pos ⟨hz,hm⟩
      rw [h4,h5]
      linarith only [h3,h1]
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  obtain ⟨n,hn,hn0,hn1⟩ := w N
  have hneg := (hN n hn).2 hn0 hn1
  have hmono (m : ℕ) (hm : n ≤ m) : T m+credit m ≤ T n+credit n := by
    induction m,hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact (hN _ (hn.trans hm)).1.trans ih
  obtain ⟨m,hm,hx⟩ := ((eventually_ge_atTop n).and (hl.eventually (lt_mem_nhds hneg))).exists
  linarith only [hp m,hmono m hm,hx]

#print axioms Opp.no_recurrence
end MAIS.CoinLine.Parity.Sparse
end

/-! Consequence for the original initialization, no surrogate trajectory
parameters or sparse-word assumptions. -/

noncomputable section
namespace MAIS.CoinLine.Parity.Sparse
open Mixed Filter SingleTail MeasureTheory
open scoped Topology Classical
attribute [local irreducible] live
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
variable {η : ℝ} {Y : ℕ → State} {U : Hidden} {t : Site} {j : ℕ}

attribute [local instance] netHaar

theorem no_opposite (he : 0<η) (he' : η ≤ ηA)
    (hpos : ∀ U : Hidden, ∀ I A : Finset Site, 0 < crossCoeff η U I A) :
    ∀ᵐ S : State ∂volume, ∀ U, VisibleEnd η S U → energy (unpack S) ≤ 47/η →
    ∀ t : Site, g U t = 0 → (∀ i, i ≠ t → g U i ≠ 0) →
      label t * normal (live L U) t < 0 → 0 < label t * normal (insert t (live L U)) t → False := by
  filter_upwards [no_frozen_endpoint he,opposite_lower_negative he he',
    ae_opposite_double_subcritical_impossible he he'] with S hf hneg hpos' U hv hE t ht huniq ho hi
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
  obtain ⟨i,_,hi'⟩ := hv.2.2.2.2.2.2.2.2 hE
  have hnf := hf U ha hu ⟨i,hi'⟩
  have hh := hpos' U hv hE t ht huniq ho hi
  rw [mul_max_of_nonneg _ _ (sq_nonneg η),le_max_iff] at hh
  have hl := hneg U hv hE t ht huniq ho hi
  rcases hl with hl|hl
  · have hu : 0≤SingleTail.exponent η U (insert t (live L U)) := by
      unfold SingleTail.exponent at hl ⊢
      rcases hh with h|h <;> linarith only [hl,h]
    have s : OrderSide η U t (live L U) (insert t (live L U)) := ⟨.inl ⟨rfl,rfl⟩,hl,hu,hpos ..⟩
    exact h.no_recurrence e s (s.recurrent e hnf)
  · have hu : 0≤SingleTail.exponent η U (live L U) := by
      unfold SingleTail.exponent at hl ⊢
      rcases hh with h|h <;> linarith only [hl,h]
    have s : OrderSide η U t (insert t (live L U)) (live L U) := ⟨.inr ⟨rfl,rfl⟩,hl,hu,hpos ..⟩
    exact h.no_recurrence e s (s.recurrent e hnf)

theorem same_only :
    ∀ᶠ η : ℝ in 𝓝 0, 0 < η →
    ∀ᵐ S : State ∂volume, ∀ U, VisibleEnd η S U → energy (unpack S) ≤ 47/η →
    ∀ t : Site, g U t = 0 → (∀ i, i ≠ t → g U i ≠ 0) →
      ((0 < normal (live L U) t ∧ 0 < normal (insert t (live L U)) t) ∨
        (normal (live L U) t < 0 ∧ normal (insert t (live L U)) t < 0)) := by
  filter_upwards [crossCoeff_pos_eventual,gt_mem_nhds (show 0<ηA by norm_num [ηA])] with η hp hη he
  filter_upwards [no_opposite he hη.le hp,ae_no_zero_inactive he] with S h1 h2 U hv hE t ht huniq
  have hF := h2 U hv hE t ht huniq
  have hG := Neutral.visible_no_active_zero hv hE ht huniq
  have hh : label t ≠ 0 := fun hx => by have := label_sq t;rw [hx] at this;norm_num at this
  have hO := h1 U hv hE t ht huniq
  have hX : 0 < ip (x t) (x t) := by unfold ip x;dsimp;positivity
  have hlt : label t * normal (live L U) t < label t * normal (insert t (live L U)) t := by
    rw [switch_normal (show t ∉ live L U by rw [mem_live,ht];exact lt_irrefl _)]
    exact lt_add_of_pos_right _ (mul_pos (half_pos (weight_pos input.2.2.1 input.2.2.2.1.le t)) hX)
  have hs : 0 < label t * normal (live L U) t * (label t * normal (insert t (live L U)) t) := by
    rcases lt_or_gt_of_ne (mul_ne_zero hh hF) with hx|hx
    · exact mul_pos_of_neg_of_neg hx (lt_of_le_of_ne (le_of_not_gt (hO hx)) (mul_ne_zero hh hG))
    · exact mul_pos hx (hx.trans hlt)
  rw [mul_mul_mul_comm,←pow_two,label_sq,one_mul] at hs
  exact mul_pos_iff.mp hs

#print axioms no_opposite
#print axioms same_only
end MAIS.CoinLine.Parity.Sparse
end

