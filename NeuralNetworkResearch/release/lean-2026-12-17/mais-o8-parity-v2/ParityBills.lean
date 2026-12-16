import ParityArc

/-! Uniform (4a). We give the stronger ambient hidden bound instead of
     projecting first, as well as the error constants. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Real Filter
open scoped Topology
variable {η A : ℝ} {Y : ℕ → State} {U : Hidden}

theorem latent_velocity (he : 0 < η) (S : State) :
    ‖u (update L eps η S)-u S‖ ≤ 2000*(η*|a S|) := by
  apply le_of_sq_le_sq _ (by positivity)
  refine le_trans (size_ge _) ((size_cap he S).trans ?_)
  have h := pow_le_pow_left₀ (τ_nn he S) (τ_le he (le_refl |a S|)) 2
  rw [mul_pow (2000:ℝ)]
  linarith [sq_nonneg (η*|a S|)]

theorem latent_travel (he : 0 < η) (hy : motion η Y) {n m : ℕ} (hn : n ≤ m) :
    ‖u (Y m)-u (Y n)‖ ≤ 2000*(clock η Y m-clock η Y n) := by
  induction m,hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    refine (norm_sub_le_norm_sub_add_norm_sub _ (u (Y m)) _).trans ?_
    have h := latent_velocity he (Y m)
    rw [←hy m] at h
    linarith [tick η Y m]

theorem terminal_grad (hy : ToEnd η Y U) :
    Tendsto (fun m => η*grad0 (Y m)) atTop (𝓝 0) := by
  have ha := hy.2.2.2.1
  have hq := curvature_limit η ha hy.2.2.2.2
  have hx := ((tendsto_add_atTop_iff_nat 1).mpr ha).sub
    ((hq.const_sub 1).mul ha)
  rw [mul_zero, sub_zero] at hx
  apply hx.congr
  intro m
  change a (Y (m+1)) - (1-curvature η (Y m))*a (Y m) = η*grad0 (Y m)
  rw [hy.1 m,secant_step,add_sub_cancel_left]

theorem grad_bill (he : 0 < η) (he' : η ≤ ηA) (hy : ToEnd η Y U)
    (hw : narrow η Y) (n : ℕ) :
    |η*grad0 (Y n)| ≤ (10^15*η^2) * pair_ampl Y n := by
  have ht := ((terminal_grad hy).sub_const (η*grad0 (Y n))).abs
  rw [zero_sub,abs_neg] at ht
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop n] with m hm
  change |η*grad0 (Y m)-η*grad0 (Y n)| ≤ _
  rw [←mul_sub, abs_mul,abs_of_pos he]
  have hh := (base_travel he hy.1 hm).trans
    (mul_le_mul_of_nonneg_left (short_clock he he' hy hw hm) (by norm_num))
  exact (mul_le_mul_of_nonneg_left hh he.le).trans_eq (by ring)

theorem pair_bill (he : 0 < η) (he' : η ≤ ηA) (hy : ToEnd η Y U)
    (hw : narrow η Y) (n : ℕ) : pair_ampl Y n ≤ 3*|a (Y n)| := by
  have hh : 10^15*η^2 ≤ (1:ℝ)/3 := by
    have hp := pow_le_pow_left₀ he.le he' 2
    unfold ηA at hp;linarith
  have hb := (grad_bill he he' hy hw n).trans
    (mul_le_mul_of_nonneg_right hh (by unfold pair_ampl; positivity))
  have hu : |1-curvature η (Y n)| ≤ 1 := by
    exact abs_le.mpr (by constructor <;> linarith [(hw n).1,(hw n).2])
  have hs : |a (Y (n+1))| ≤ |a (Y n)|+|η*grad0 (Y n)| := by
    rw [hy.1 n,secant_step]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add_right (mul_le_of_le_one_left (abs_nonneg _) hu) _
  unfold pair_ampl at *
  linarith

theorem ambient_bill (he : 0 < η) (he' : η ≤ ηA) (hy : ToEnd η Y U)
    (hw : narrow η Y) (n : ℕ) :
    ‖u (Y n)-U‖ ≤ 6000000000000*(η*|a (Y n)|) := by
  rw [norm_sub_rev]
  apply le_of_tendsto (hy.2.2.2.2.sub_const (u (Y n))).norm
  filter_upwards [eventually_ge_atTop n] with m hm
  have hh := (latent_travel he hy.1 hm).trans
    (mul_le_mul_of_nonneg_left (short_clock he he' hy hw hm) (by norm_num))
  exact hh.trans (by linarith [mul_le_mul_of_nonneg_left (pair_bill he he' hy hw n) he.le])

theorem ratio_bill (he : 0 < η) (he' : η ≤ ηA) (hy : ToEnd η Y U)
    (hw : narrow η Y) (n : ℕ) :
    |(|a (Y (n+1))|/|a (Y n)|) - (curvature η (Y n)-1)| ≤ 3*10^15*η^2 := by
  have hn := abs_pos.mpr (hy.2.1 n)
  rw [div_sub' hn.ne',mul_comm |a (Y n)| (curvature η (Y n)-1),abs_div,abs_of_pos hn,div_le_iff₀ hn]
  have hb : 0 < curvature η (Y n)-1 := by linarith [(hw n).1]
  have ht := (grad_bill he he' hy hw n).trans
    (mul_le_mul_of_nonneg_left (pair_bill he he' hy hw n) (by positivity))
  have hh := abs_norm_sub_norm_le (a (Y (n+1))) ((1-curvature η (Y n))*a (Y n))
  simp only [Real.norm_eq_abs] at hh
  rw [abs_mul,abs_sub_comm (1:ℝ),abs_of_pos hb,hy.1 n,secant_step,add_sub_cancel_left] at hh
  rw [hy.1 n,secant_step]
  apply hh.trans
  exact ht.trans_eq (by ring)

end MAIS.CoinLine.Parity
