module

public import LogRank.RefineRateStep

/-! The successor cap costs only a vanishing relative excess over
72000 times n log n. The estimate includes the final additive unit. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Refine.Rate

open Real Filter
variable {q n : ℕ} {δ : ℝ}

private theorem log_succ {x : ℝ} (hx : 1 ≤ x) : log (x+1) ≤ log 2+log x := by
  have hp : 0 < x := zero_lt_one.trans_le hx
  rw [← log_mul (by norm_num) hp.ne']
  exact log_le_log (by positivity) (by linarith only [hx])

private theorem upper_aux {u t : ℝ} (hu : 2 ≤ u) (ht : 0 ≤ log t)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hn : 2 ≤ δ*t) (hl : log u ≤ (1+δ)*log t) :
    log 2 + 72000*(t+1)*log u ≤ (72000+216000*δ)*(t*log t) := by
  have h₀ : 0 ≤ log u := log_nonneg (by linarith only [hu])
  have h₁ := log_le_log (by norm_num : (0:ℝ) < 2) hu
  have h₂ : 0 < t := pos_of_mul_pos_right (by linarith only [hn] : 0 < δ*t) hd.le
  calc
    _ ≤ 72000*(t+2)*log u := by linarith only [h₀,h₁]
    _ ≤ 72000*((1+δ)*t)*((1+δ)*log t) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hn]) (by norm_num)) hl
        h₀ (by positivity)
    _ = 72000*(1+δ)^2*(t*log t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by linarith only [mul_le_mul_of_nonneg_left hd' hd.le]) (mul_nonneg h₂.le ht)

set_option exponentiation.threshold 74000 in
theorem upper (hq : 1 ≤ q) (hn : 1 ≤ n) (hd : 0 < δ) (hd' : δ ≤ 1)
    (ht : 2 ≤ δ*n) (hl : log (2*(q:ℝ)) ≤ δ*log n) :
    log (((((q*(n+1))^(n+1)):ℕ):ℝ)^72000+1) ≤
      (72000+216000*δ)*((n:ℝ)*log n) := by
  let u := (q:ℝ)*(n+1)
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hu : 2 ≤ u := (by linarith only [hn'] : (2:ℝ) ≤ n+1).trans
    (le_mul_of_one_le_left (by positivity) hq')
  have hp : 0 < u := by linarith only [hu]
  have hm : u ≤ 2*(q:ℝ)*n := by
    unfold u
    linarith only [mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg (α:=ℝ) q)]
  have hx := log_le_log hp hm
  rw [log_mul (by positivity : 2*(q:ℝ) ≠ 0) (by positivity : (n:ℝ) ≠ 0)] at hx
  have hlog : log u ≤ (1+δ)*log n := by linarith only [hx,hl]
  have hlow : 1 ≤ u := by linarith only [hu]
  rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  change log ((u^(n+1))^72000+1) ≤ _
  apply (log_succ (one_le_pow₀ (one_le_pow₀ hlow))).trans
  rw [log_pow,log_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,← mul_assoc]
  exact upper_aux hu (log_nonneg hn') hd hd' ht hlog

theorem eventually_large (q : ℕ) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 1 ≤ log (n:ℝ) ∧ 2 ≤ δ*n ∧
      log (2*(q:ℝ)) ≤ δ*log n := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop := tendsto_log_atTop.comp ht
  filter_upwards [eventually_ge_atTop 1,hl.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (2/δ)),
    hl.eventually (eventually_ge_atTop (log (2*(q:ℝ))/δ))] with n hn h₁ h₂ h₃
  exact ⟨hn,h₁,(div_le_iff₀' hd).mp h₂,(div_le_iff₀' hd).mp h₃⟩

end LogRank.Refine.Rate
