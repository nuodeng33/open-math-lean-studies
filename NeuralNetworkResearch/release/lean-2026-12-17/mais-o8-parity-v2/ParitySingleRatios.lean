import ParitySingleGates

/-! Positive two-step recurrences. A uniformly positive gap 1−q ruling
out ratios near one is proved by a discrete two-step repulsion argument. -/
noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail
open Filter Real Mixed
open scoped Topology

theorem ratio_bounded {r p f : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (h : ∀ᶠ n in atTop, r n*(p n+r (n+1)) = f n)
    {l u a b : ℝ} (_hl : 0 < l) (ha : 0 < a)
    (hf : ∀ᶠ n in atTop, l ≤ f n ∧ f n ≤ u)
    (hp : ∀ᶠ n in atTop, a ≤ p n ∧ p n ≤ b) :
    ∀ᶠ n in atTop, l / (b+u/a) ≤ r n ∧ r n ≤ u/a := by
  have hU : ∀ᶠ n in atTop, r n ≤ u/a := by
    filter_upwards [h,hf,hp] with n hn hfn hpn
    apply (le_div_iff₀ ha).mpr
    linarith only [hn,hfn.2,mul_le_mul_of_nonneg_left
      (show a ≤ p n + r (n+1) by linarith only [hpn.1,hr (n+1)]) (hr n).le]
  have hu₁ : ∀ᶠ n in atTop, r (n+1) ≤ u/a :=
    ((tendsto_add_atTop_iff_nat 1).mpr tendsto_id).eventually hU
  have hden : 0 < b+u/a := by
    obtain ⟨n,hn,hp'⟩ := ((hU.and hp)).exists
    linarith only [ha,hp'.1,hp'.2,hr n,hn]
  filter_upwards [h,hf,hp,hU,hu₁] with n hn hfn hpn hUn hu1
  refine ⟨(div_le_iff₀ hden).mpr ?_,hUn⟩
  linarith only [hn,hfn.1,mul_le_mul_of_nonneg_left (add_le_add hpn.2 hu1) (hr n).le]

theorem eventual_ratio_contract {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (κ e : ℝ) (hκ : 0 < κ) (hκ' : κ < 1) (_he : 0 ≤ e) (hs : e ≤ κ^2/16)
    (h : ∀ᶠ n in atTop, |r n*(κ+r (n+1))-(1-κ)| ≤ e) :
    ∀ᶠ n in atTop, r n < 1-κ/2 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have hR (n : ℕ) (hn : N ≤ n) : r n ≤ 2/κ := by
    apply (le_div_iff₀ hκ).mpr
    have h0 := (abs_le.mp (hN n hn)).2
    have h1 := mul_pos (hr n) (hr (n+1))
    have h2 := mul_nonneg hκ.le (sub_nonneg.mpr hκ'.le)
    nlinarith only [h0,h1,h2,hs,hκ',hκ]
  have hmove (n : ℕ) (hn : N ≤ n) (hx : 1-κ/2 ≤ r n) :
      r n + κ^3/32 ≤ r (n+2) := by
    have h0 := (abs_le.mp (hN n hn)).2
    have h1 := (abs_le.mp (hN (n+1) (by omega))).1
    have hK : 0 ≤ κ*(1-κ) := mul_nonneg hκ.le (by linarith)
    have hmid : r (n+1) < 1-κ := by
      by_contra! hh
      have hp := mul_le_mul hx (show κ+(1-κ) ≤ κ+r (n+1) by linarith)
        (by linarith) (hr n).le
      nlinarith only [hp,h0,hs,hK,hκ, hκ']
    have hgap : κ^2/2 ≤ κ*(r n-r (n+1)) :=
      by linarith only [mul_le_mul_of_nonneg_left (show κ/2 ≤ r n-r (n+1) by linarith only [hx,hmid]) hκ.le]
    have hc : κ^2/4 ≤ r (n+1)*(r (n+2)-r n) := by linarith only [h0,h1,hgap,hs,sq_nonneg κ]
    by_contra! hn'
    have hK3 := pow_pos hκ 3
    have hd := mul_lt_mul_of_pos_left hn' (hr (n+1))
    have hf := mul_le_mul_of_nonneg_right hmid.le (by positivity : 0 ≤ κ^3 / 32)
    have hx' := mul_le_mul_of_nonneg_right hκ'.le (by positivity : 0 ≤ κ^2)
    have hx'' := mul_le_mul_of_nonneg_left hκ'.le (by positivity : 0 ≤ κ^3)
    nlinarith only [hc,hd,hf,hx',hx'',sq_nonneg κ]
  refine eventually_atTop.mpr ⟨N,?_⟩
  intro n hn
  by_contra! hbad
  have grow (k : ℕ) : r n + (k:ℝ)*(κ^3/32) ≤ r (n+2*k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hh := hmove (n+2*k) (by omega) (by
        have hp : 0 ≤ (k:ℝ)*(κ^3/32) := by positivity
        linarith only [ih,hbad,hp])
      rw [show n+2*k+2=n+2*(k+1) by omega] at hh
      push_cast
      linarith only [hh,ih]
  obtain ⟨k,hk⟩ := exists_nat_gt ((2/κ-r n)/(κ^3/32))
  have hx := (div_lt_iff₀ (show 0 < κ^3/32 by positivity)).mp hk
  linarith only [grow k,hx,hR (n+2*k) (by omega)]

def amplitude (Y : ℕ → State) (n : ℕ) := |a (Y n)|
def rate (Y : ℕ → State) (n : ℕ) := amplitude Y (n+1) / amplitude Y n

private theorem abs_pair {x y z p q e : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : (0 < y ↔ ¬ 0 < x)) (hyz : (0 < z ↔ ¬ 0 < y))
    (h : |z - (p*y+q*x)| ≤ e*|x|) :
    |(|z| + p*|y| - q*|x|)| ≤ e*|x| := by
  rcases lt_or_gt_of_ne hx with hx|hx
  · have hy := hxy.mpr hx.not_gt
    have hz := lt_of_le_of_ne (le_of_not_gt (fun h => (hyz.mp h) hy)) hz
    rw [abs_of_neg hx,abs_of_pos hy,abs_of_neg hz]
    rw [abs_of_neg hx] at h
    rw [show -z+p*y-q*(-x) = -(z-(p*y+q*x)) by ring,abs_neg]
    exact h
  · have hy := lt_of_le_of_ne (le_of_not_gt (fun h => (hxy.mp h) hx)) hy
    have hz := hyz.mpr hy.not_gt
    rw [abs_of_pos hx,abs_of_neg hy,abs_of_pos hz]
    rw [abs_of_pos hx] at h
    convert h using 2 <;> ring

theorem two_step_ratios {η : ℝ} (he : 0 < η) (he' : η ≤ ηA)
    {Y : ℕ → State} (hy : motion η Y) (ha0 : ∀ n, a (Y n) ≠ 0) (hAlt : Alternates Y) :
    ∀ᶠ n in atTop, |rate Y n*(2-curvature η (Y (n+1))+rate Y (n+1)) -
      (curvature η (Y n)-1)| ≤ η/2 := by
  let r := rate Y
  have hpp (n : ℕ) : 0 < amplitude Y n := abs_pos.mpr (ha0 n)
  have heq (n : ℕ) : r n*(2-curvature η (Y (n+1))+r (n+1)) =
      (amplitude Y (n+2)+(2-curvature η (Y (n+1)))*amplitude Y (n+1))/amplitude Y n := by
    unfold r rate
    field_simp [(hpp n).ne',(hpp (n+1)).ne']; ring
  show ∀ᶠ n in atTop, |r n*(2-curvature η (Y (n+1))+r (n+1)) -
    (curvature η (Y n)-1)| ≤ η/2
  obtain ⟨N,hN⟩ := eventually_atTop.mp hAlt
  filter_upwards [eventually_ge_atTop N] with n hn
  have hh := abs_pair (ha0 n) (ha0 (n+1)) (ha0 (n+2)) (hN n hn)
    (hN (n+1) (by omega)) (show |a (Y (n+2)) - _| ≤ η/2 * |a (Y n)| by
      simpa only [div_mul_eq_mul_div, mul_div_assoc] using two_step he he' hy n)
  rw [heq]
  rw [show (amplitude Y (n+2)+(2-curvature η (Y (n+1)))*amplitude Y (n+1))/amplitude Y n -
    (curvature η (Y n)-1) =
    (amplitude Y (n+2)+(2-curvature η (Y (n+1)))*amplitude Y (n+1) -
      (curvature η (Y n)-1)*amplitude Y n)/amplitude Y n from by
        rw [sub_div,mul_div_cancel_right₀ _ (hpp n).ne']]
  rw [abs_div,abs_of_pos (hpp n),div_le_iff₀ (hpp n)]
  exact hh

theorem physical_ratio_bound {η : ℝ} (he : 0 < η) (he' : η ≤ ηA)
    {Y : ℕ → State} {U : Hidden}
    (hy : motion η Y) (ha0 : ∀ n, a (Y n) ≠ 0)
    (ha : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) (hAlt : Alternates Y)
    (hql : η/2 < limitQ η U-1) (hqu : limitQ η U < 2) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ᶠ n in atTop, l ≤ rate Y n ∧ rate Y n ≤ u := by
  let q := limitQ η U-1
  let κ := 2-limitQ η U
  let r := rate Y
  have hκ : 0 < κ := by unfold κ;linarith
  have hq : η/2 < q := hql
  have hpp (n : ℕ) : 0 < amplitude Y n := abs_pos.mpr (ha0 n)
  have hr (n : ℕ) : 0 < r n := div_pos (hpp _) (hpp _)
  have hN := two_step_ratios he he' hy ha0 hAlt
  have hc := curvature_limit η ha hu
  have hc₁ := ((tendsto_add_atTop_iff_nat 1).mpr tendsto_id)
  let l := (q-η/2)/2
  let u := q+η/2+1
  have hl : 0 < l := by unfold l;linarith
  have hU : 0 < u := by unfold u;linarith
  have hF : ∀ᶠ n in atTop,
      l ≤ r n*(2-curvature η (Y (n+1))+r (n+1)) ∧
      r n*(2-curvature η (Y (n+1))+r (n+1)) ≤ u := by
    have hh1 : limitQ η U-l < limitQ η U := by linarith
    have hh2 : limitQ η U < limitQ η U+1 := by linarith
    have hA := hc.eventually (Ioo_mem_nhds hh1 hh2)
    filter_upwards [hN,hA] with n hn hn'
    have h1 := abs_le.mp hn
    unfold l u q at *
    exact ⟨by linarith only [h1.1,hn'.1,hql],by linarith only [h1.2,hn'.2]⟩
  have hP : ∀ᶠ n in atTop, κ/2 ≤ 2-curvature η (Y (n+1)) ∧ 2-curvature η (Y (n+1)) ≤ 2*κ := by
    have h1 : 2-2*κ < limitQ η U := by unfold κ at *;linarith
    have h2 : limitQ η U < 2-κ/2 := by unfold κ at *;linarith
    filter_upwards [hc₁.eventually (hc.eventually (Ioo_mem_nhds h1 h2))] with n hn
    simp only [id_eq] at hn
    exact ⟨by linarith only [hn.2],by linarith only [hn.1]⟩
  have hh := ratio_bounded hr (Eventually.of_forall fun _ => rfl) hl
    (show 0 < κ/2 by positivity) hF hP
  exact ⟨_,_,by positivity,by positivity,hh⟩

#print axioms ratio_bounded
#print axioms eventual_ratio_contract
#print axioms physical_ratio_bound

theorem physical_ratio_contract {η : ℝ} (he : 0 < η) (he' : η ≤ ηA)
    {Y : ℕ → State} {U : Hidden}
    (hy : motion η Y) (ha0 : ∀ n, a (Y n) ≠ 0)
    (ha : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) (hAlt : Alternates Y)
    (hql : η/2 < limitQ η U-1) (hqu : limitQ η U < 2)
    (hSmall : η/2 < (2-limitQ η U)^2/16) :
    ∀ᶠ n in atTop, rate Y n < 1-(2-limitQ η U)/2 := by
  let κ := 2-limitQ η U
  let e := (η/2+κ^2/16)/2
  have he0 : η/2 < e := by unfold e κ;linarith
  have he1 : e ≤ κ^2/16 := by unfold e κ;linarith
  have hκ : 0 < κ := by unfold κ;linarith
  have hκ' : κ < 1 := by unfold κ;linarith
  have hr (n : ℕ) : 0 < rate Y n :=
    div_pos (abs_pos.mpr (ha0 _)) (abs_pos.mpr (ha0 _))
  obtain ⟨l,u,hl,hu',hb⟩ := physical_ratio_bound he he' hy ha0 ha hu hAlt hql hqu
  let δ := (e-η/2)/(u+1)
  have hd : 0 < δ := div_pos (sub_pos.mpr he0) (by positivity)
  have hδ : (u+1)*δ=e-η/2 := by unfold δ;field_simp
  have hQ : ∀ᶠ n in atTop, |curvature η (Y n)-limitQ η U| < δ := by
    exact ((curvature_limit η ha hu).sub_const (limitQ η U)).abs.eventually
      (by simpa only [sub_self,abs_zero] using gt_mem_nhds hd
        : ∀ᶠ q in 𝓝 |limitQ η U-limitQ η U|, q < δ)
  have hQ' : ∀ᶠ n in atTop, |curvature η (Y (n+1))-limitQ η U| < δ :=
    ((tendsto_add_atTop_iff_nat 1).mpr tendsto_id).eventually hQ
  apply eventual_ratio_contract hr κ e hκ hκ' (by linarith) he1
  filter_upwards [two_step_ratios he he' hy ha0 hAlt,hb,hQ,hQ'] with n hn hb' hq hq'
  have hp : |rate Y n * (curvature η (Y (n+1))-limitQ η U)| ≤ u*δ := by
    rw [abs_mul,abs_of_pos (hr n)]
    exact mul_le_mul hb'.2 hq'.le (abs_nonneg _) hu'.le
  rw [show rate Y n*(κ+rate Y (n+1))-(1-κ) =
      (rate Y n*(2-curvature η (Y (n+1))+rate Y (n+1))-(curvature η (Y n)-1))+
      rate Y n*(curvature η (Y (n+1))-limitQ η U) +
      (curvature η (Y n)-limitQ η U) from by unfold κ;ring]
  linarith only [abs_add_le (rate Y n*(2-curvature η (Y (n+1))+rate Y (n+1))-(curvature η (Y n)-1))
    (rate Y n*(curvature η (Y (n+1))-limitQ η U)),
    abs_add_le ((rate Y n*(2-curvature η (Y (n+1))+rate Y (n+1))-(curvature η (Y n)-1))+
      rate Y n*(curvature η (Y (n+1))-limitQ η U)) (curvature η (Y n)-limitQ η U),
    hn,hp,hq.le,hδ]

#print axioms physical_ratio_contract
end MAIS.CoinLine.Parity.SingleTail
