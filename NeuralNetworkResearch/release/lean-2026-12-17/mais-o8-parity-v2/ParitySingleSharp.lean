import ParitySingleAway

/-! Keep η in the physical hidden increment instead of replacing
it by ηA before bounding the readout's two-step error. -/
noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail
open Finset Mixed Filter Real
open scoped Topology

theorem step_cap_with_eta {η : ℝ} (he : 0 < η) (S : State) (i : Site) :
    |g (u (update L eps η S)) i - g (u S) i| ≤ 2000000*η*|a S| := by
  have hs : |∑ j ∈ live L (u S), flow S j * ip (x j) (x i)| ≤ 2000000 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply le_trans (b:=∑ j ∈ live L (u S), Mixed.residual eps S j * 2000000)
    · refine sum_le_sum fun j _ => ?_
      rw [abs_mul,abs_flow]
      exact mul_le_mul_of_nonneg_left (ip_cap j i)
        (res_pos input.2.2.1 input.2.2.2.1.le S j).le
    · rw [←sum_mul]
      exact mul_le_of_le_one_left (by norm_num)
        (res_mass (by decide : 0 < L) input.2.2.1 input.2.2.2.1.le S (u S))
  unfold g u
  rw [full_gate,add_sub_cancel_left,abs_mul,abs_mul,abs_of_pos he]
  have hh := mul_le_mul_of_nonneg_left hs (mul_nonneg he.le (abs_nonneg (a S)))
  change η * |a S| * |∑ j ∈ live L (u S), flow S j * ip (x j) (x i)| ≤ _
  nlinarith only [hh]

theorem grad_increment_with_eta {η : ℝ} (he : 0 < η) (S : State) :
    |grad0 (update L eps η S)-grad0 S| ≤ 1000000*η*|a S| := by
  rw [grad0,grad0,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (b:=∑ i : Site, weight eps i * (1000000*η*|a S|))
  · refine sum_le_sum fun i _ => ?_
    have hw := weight_pos input.2.2.1 input.2.2.2.1.le i
    unfold xlinear
    rw [←mul_sub,abs_mul,abs_mul,abs_label,mul_one,abs_of_pos (by positivity : 0 < weight eps i/2)]
    have h := mul_le_mul_of_nonneg_left ((clamp_close _ _).trans (step_cap_with_eta he S i))
      (by positivity : 0 ≤ weight eps i/2)
    linarith only [h]
  · rw [←sum_mul,total_weight (by decide : 0 < L),one_mul]

theorem two_step_with_eta {η : ℝ} (he : 0 < η) {Y : ℕ → State}
    (hy : motion η Y) (n : ℕ) :
    |a (Y (n+2))-((2-curvature η (Y (n+1)))*a (Y (n+1))+
      (curvature η (Y n)-1)*a (Y n))| ≤ (1000000*η^2)*|a (Y n)| := by
  have eq (k : ℕ) : a (Y (k+1)) = (1-curvature η (Y k))*a (Y k) + η*grad0 (Y k) := by
    rw [hy k,secant_step]
  have hi := grad_increment_with_eta he (Y n)
  rw [←hy n] at hi
  rw [show a (Y (n+2))-((2-curvature η (Y (n+1)))*a (Y (n+1))+
      (curvature η (Y n)-1)*a (Y n)) = η*(grad0 (Y (n+1))-grad0 (Y n)) from
        by linarith only [eq (n+1),eq n],abs_mul,abs_of_pos he]
  linarith only [mul_le_mul_of_nonneg_left hi he.le]

open private MAIS.CoinLine.Parity.SingleTail.abs_pair from ParitySingleRatios in
theorem two_step_ratios_sharp {η : ℝ} (he : 0 < η)
    {Y : ℕ → State} (hy : motion η Y) (ha0 : ∀ n, a (Y n) ≠ 0) (hAlt : Alternates Y) :
    ∀ᶠ n in atTop, |rate Y n*(2-curvature η (Y (n+1))+rate Y (n+1)) -
      (curvature η (Y n)-1)| ≤ 1000000*η^2 := by
  let r := rate Y
  have hpp (n : ℕ) : 0 < amplitude Y n := abs_pos.mpr (ha0 n)
  have heq (n : ℕ) : r n*(2-curvature η (Y (n+1))+r (n+1)) =
      (amplitude Y (n+2)+(2-curvature η (Y (n+1)))*amplitude Y (n+1))/amplitude Y n := by
    unfold r rate
    field_simp [(hpp n).ne',(hpp (n+1)).ne'] <;> ring
  show ∀ᶠ n in atTop, |r n*(2-curvature η (Y (n+1))+r (n+1)) -
    (curvature η (Y n)-1)| ≤ 1000000*η^2
  obtain ⟨N,hN⟩ := eventually_atTop.mp hAlt
  filter_upwards [eventually_ge_atTop N] with n hn
  have hh := MAIS.CoinLine.Parity.SingleTail.abs_pair (ha0 n) (ha0 (n+1)) (ha0 (n+2)) (hN n hn)
    (hN (n+1) (by omega)) (two_step_with_eta he hy n)
  rw [heq]
  rw [show (amplitude Y (n+2)+(2-curvature η (Y (n+1)))*amplitude Y (n+1))/amplitude Y n -
    (curvature η (Y n)-1) =
    (amplitude Y (n+2)+(2-curvature η (Y (n+1)))*amplitude Y (n+1) -
      (curvature η (Y n)-1)*amplitude Y n)/amplitude Y n from by
        rw [sub_div,mul_div_cancel_right₀ _ (hpp n).ne']]
  rw [abs_div,abs_of_pos (hpp n),div_le_iff₀ (hpp n)]
  exact hh


theorem physical_ratio_contract_sharp {η : ℝ} (he : 0 < η) (he' : η ≤ ηA)
    {Y : ℕ → State} {U : Hidden}
    (hy : motion η Y) (ha0 : ∀ n, a (Y n) ≠ 0)
    (ha : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) (hAlt : Alternates Y)
    (hql : η/2 < limitQ η U-1) (hqu : limitQ η U < 2)
    (hSmall : 1000000*η^2 < (2-limitQ η U)^2/16) :
    ∀ᶠ n in atTop, rate Y n < 1-(2-limitQ η U)/2 := by
  let κ := 2-limitQ η U
  let e := (1000000*η^2+κ^2/16)/2
  have he0 : 1000000*η^2 < e := by unfold e κ;linarith
  have he1 : e ≤ κ^2/16 := by unfold e κ;linarith
  have hκ : 0 < κ := by unfold κ;linarith
  have hκ' : κ < 1 := by unfold κ;linarith
  have hr (n : ℕ) : 0 < rate Y n :=
    div_pos (abs_pos.mpr (ha0 _)) (abs_pos.mpr (ha0 _))
  obtain ⟨l,u,hl,hu',hb⟩ := physical_ratio_bound he he' hy ha0 ha hu hAlt hql hqu
  let δ := (e-1000000*η^2)/(u+1)
  have hd : 0 < δ := div_pos (sub_pos.mpr he0) (by positivity)
  have hδ : (u+1)*δ=e-1000000*η^2 := by unfold δ;field_simp
  have hQ : ∀ᶠ n in atTop, |curvature η (Y n)-limitQ η U| < δ := by
    exact ((curvature_limit η ha hu).sub_const (limitQ η U)).abs.eventually
      (by simpa only [sub_self,abs_zero] using gt_mem_nhds hd
        : ∀ᶠ q in 𝓝 |limitQ η U-limitQ η U|, q < δ)
  have hQ' : ∀ᶠ n in atTop, |curvature η (Y (n+1))-limitQ η U| < δ :=
    ((tendsto_add_atTop_iff_nat 1).mpr tendsto_id).eventually hQ
  apply eventual_ratio_contract hr κ e hκ hκ' (by linarith only [he0, sq_nonneg η]) he1
  filter_upwards [two_step_ratios_sharp he hy ha0 hAlt,hb,hQ,hQ'] with n hn hb' hq hq'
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

#print axioms physical_ratio_contract_sharp

end MAIS.CoinLine.Parity.SingleTail
