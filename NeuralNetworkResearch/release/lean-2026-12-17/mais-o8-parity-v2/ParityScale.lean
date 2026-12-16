import ParityLong

noncomputable section
namespace MAIS.CoinLine.Parity
open Finset Mixed Real Filter
open scoped Topology
variable {C ρ δ η M₀ K W k M H σ T : ℝ} {Y : ℕ → State}

theorem scales_exist (hb : 1 ≤ M₀) : ∃ K W σ, Scales M₀ K W σ := by
  let W := 10000000000000000*M₀^2
  have hd := debit_nn W
  have hr := runway_pos
  let K := (100000000+debit W)/(runway/32)
  have hk : 0 < K := div_pos (by linarith only [hd]) (by positivity)
  let σ := min (1/2) (min (1/(14000000*K)) ((runway/32)/14000000))
  have hs : 0 < σ := by unfold σ;positivity
  have h1 : σ ≤ 1/(14000000*K) := (min_le_right ..).trans (min_le_left ..)
  have h2 : σ ≤ (runway/32)/14000000 := (min_le_right ..).trans (min_le_right ..)
  refine ⟨K,W,σ,hb,le_rfl,?_,hk,?_,hs,min_le_left ..,?_,?_⟩
  · unfold W
    nlinarith
  · unfold K
    rw [div_mul_cancel₀ _ (by positivity : runway/32 ≠ 0)]
  · linarith only [(le_div_iff₀ (by positivity : 0<14000000*K)).mp h1]
  · linarith only [(le_div_iff₀ (by norm_num : (0:ℝ)<14000000)).mp h2]

theorem regular_lo (h : Smooth M₀ K W k η) (S : State) (ha : |a S| ≤ M₀)
    (hh : K*η + W/2*η*M₀^2 ≤ M₀^2/64) :
    imbalance S-M₀^2/64 ≤ regularI h S := by
  have hg := (env_bounds h.kpos S).2
  have hu : a S^2 ≤ M₀^2 := by
    rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have he := h.step
  have hw : 0 < W := by linarith only [h.wm]
  unfold regularI
  linarith only [hh,mul_le_mul_of_nonneg_left hg (mul_pos h.km he).le,
    mul_le_mul_of_nonneg_left hu (mul_pos hw he).le]

theorem regular_hi (h : Smooth M₀ K W k η) (S : State) (hh : K*k ≤ H) :
    regularI h S ≤ liftI H η S := by
  have hg := (env_bounds h.kpos S).1
  have he := h.step
  have hw : 0 < W := by linarith only [h.wm]
  have hn := mul_nonneg he.le (sq_nonneg (a S))
  unfold regularI liftI
  linarith only [mul_le_mul_of_nonneg_left hg (mul_pos h.km he).le,
    mul_le_mul_of_nonneg_right hh hn, mul_nonneg (mul_pos h.km h.kpos).le hn, mul_nonneg hw.le hn]

theorem height_choice (hp : 0 < ρ) (hK : 0 < K) (hk : 0 < k) :
    ∃ H : ℝ, 0 < H ∧ K*k ≤ H ∧ 3000001 ≤ H*ρ*unitFee := by
  let H := max (K*k) (3000001/(ρ*unitFee))
  have hl : K*k ≤ H := le_max_left .. 
  refine ⟨H,(mul_pos hK hk).trans_le hl,hl,?_⟩
  rw [mul_assoc,←div_le_iff₀ (mul_pos hp fee_pos)]
  exact le_max_right ..

theorem below {b : ℝ} (f : ℝ → ℝ) (hf : Continuous f) (hb : f 0 < b) :
    ∀ᶠ x : ℝ in 𝓝 (0:ℝ), f x ≤ b :=
  (hf.continuousAt.eventually (gt_mem_nhds hb)).mono (fun _ h => le_of_lt h)

theorem low_event (h : Barrier C ρ δ M₀) : ∀ᶠ η : ℝ in 𝓝 (0:ℝ), 0 < η → LowInput ρ M₀ η := by
  obtain ⟨K,W,σ,hh⟩ := scales_exist h.base
  obtain ⟨T,hT,hp⟩ := pays_exists hh
  let k := 4000000*K
  have hk : 0 < k := mul_pos (by norm_num) hh.Kpos
  obtain ⟨H,hH,hH',hH''⟩ := height_choice h.small hh.Kpos hk
  have hM : 0 < M₀ := by linarith only [h.base]
  filter_upwards [below (b:=1/2) (fun e => K*e*k) (by fun_prop) (by norm_num),
    below (b:=1) (fun e => 4000000000000*K*e*M₀^2) (by fun_prop) (by norm_num),
    below (b:=M₀^2/64) (fun e => K*e+W/2*e*M₀^2) (by fun_prop) (by simp;positivity),
    below (b:=1/64) (fun e => H*e) (by fun_prop) (by norm_num),
    below (b:=1/64) (fun e => 3000001*e^2) (by fun_prop) (by norm_num),
    below (b:=1/8) (fun e => e^2*cost K W*T) (by fun_prop) (by norm_num),
    below (b:=σ) (fun e => 8*e*cost K W*(T+1)) (by fun_prop) (by simpa using hh.tiny),
    below (b:=σ) (fun e => 2000000*e*M₀^2*(T+1)) (by fun_prop) (by simpa using hh.tiny),
    below (b:=1) (fun e => 2000000*W*e*(T+1)) (by fun_prop) (by norm_num),
    gt_mem_nhds (zero_lt_one : (0:ℝ)<1)] with η h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  intro he Y hy ha hr
  have hx : Smooth M₀ K W k η := ⟨h.base,hh.Kpos,hh.Wpos,le_rfl,h1,h2,he⟩
  refine ⟨H,T,fun i => regularI hx (Y i),hH'',hT,hH,h4,h5,?_,?_,?_,?_⟩
  · exact fun n hn => regular_lo hx _ hn.le h3
  · exact fun n _ => regular_hi hx _ hH'
  · exact fun _ _ hl hb ht => reserve_short hx hy h6 hl hb ht
  · exact fun _ _ hl hb hd hg => reserve_long hx hh hy ha hr hT hp h10.le h7 h8 h9 hl hb hd hg

end MAIS.CoinLine.Parity
