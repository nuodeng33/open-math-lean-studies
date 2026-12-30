module

public import LogRank.RefineRateLog

/-! Optimize the unrestricted communication bound at the first
admissible integer parameter, for all sufficiently large rank caps. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Refine

open Filter Real
open scoped Classical
set_option exponentiation.threshold 74000

/-- Any coefficient strictly above the limiting value works. -/
theorem eventually_parameters_of_lt {C : ℝ} (hC : 72000 / √5756 < C) :
    ∀ᶠ r : ℕ in atTop, ∃ k s B : ℕ, Parameters k s B ∧ r+1 ≤ B^(2878*k) ∧
      (B:ℝ)^72000+1 ≤ exp (C*√((2+log ((r:ℝ)+1))*log (2+log ((r:ℝ)+1)))) := by
  have hs : (0:ℝ) < √5756 := by positivity
  have hc := (div_lt_iff₀ hs).mp hC
  have hp : 0 < C := pos_of_mul_pos_left (by linarith only [hc] : 0 < C*√5756) hs.le
  let δ := min 1 ((C*√5756-72000)/216000)
  have hd : 0 < δ := lt_min one_pos (div_pos (sub_pos.mpr hc) (by norm_num))
  have hd' : δ ≤ 1 := min_le_left _ _
  have he : 72000+216000*δ ≤ C*√5756 := by
    have hu : δ ≤ (C*√5756-72000)/216000 := min_le_right _ _
    linarith only [hu]
  obtain ⟨q,hq,hq'⟩ : ∃ q : ℕ, 2^96 ≤ q ∧ 5000 ≤ q :=
    ⟨max _ _, le_max_left _ _, le_max_right _ _⟩
  have hq₀ : 1 ≤ q := by omega
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Rate.eventually_large q hd)
  filter_upwards [eventually_ge_atTop (Rate.cap q N)] with r hr
  obtain ⟨n,hn,hlo,hhi⟩ := Rate.bracket hq₀ (hN N le_rfl).1 hr
  obtain ⟨hn₀,hl,ha,hb⟩ := hN n hn
  have hparam : Parameters (n+1) (q*(n+1)) ((q*(n+1))^(n+1)) :=
    ⟨Nat.succ_pos _,hq.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)),
      Nat.mul_le_mul_right _ hq',rfl⟩
  refine ⟨_,_,_,hparam,hhi,?_⟩
  apply (log_le_iff_le_exp (by positivity)).mp
  have hnlog : 0 ≤ log (n:ℝ) := zero_le_one.trans hl
  exact (Rate.upper hq₀ hn₀ hd hd' ha hb).trans
    ((mul_le_mul_of_nonneg_right he (mul_nonneg (Nat.cast_nonneg n) hnlog)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (Rate.lower hn₀ hl hlo) hp.le))

theorem eventually_parameters :
    ∀ᶠ r : ℕ in atTop, ∃ k s B : ℕ, Parameters k s B ∧ r+1 ≤ B^(2878*k) ∧
      (B:ℝ)^72000+1 ≤ exp (960*√((2+log ((r:ℝ)+1))*log (2+log ((r:ℝ)+1)))) := by
  apply eventually_parameters_of_lt
  have h : (75:ℝ) < √5756 := by
    nlinarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 5756),
      sqrt_nonneg (5756:ℝ)]
  exact (div_lt_iff₀ (by positivity)).mpr (by linarith only [h])

end LogRank.Refine
