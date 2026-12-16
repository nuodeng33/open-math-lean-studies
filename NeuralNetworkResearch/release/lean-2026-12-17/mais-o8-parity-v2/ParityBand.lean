import ParityCoeff

/-! Equation (8) as a stepwise theorem on physical trajectories.
    The ratio hypothesis is reusable on either the local or positive chart. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Real Filter
open scoped Topology
variable {η q₀ ρ d : ℝ} {Y : ℕ → State} {U : Hidden}

theorem arc_spec (hw : arc η U) :
    1/10^9 ≤ limitQ η U-1 ∧ limitQ η U-1 ≤ 1-2/10^9 := by
  unfold arc L at hw
  norm_num at hw
  constructor <;> linarith

def band (Y : ℕ → State) (U : Hidden) (q₀ d : ℝ) :=
  (1-d)*D q₀*a (Y 0)^2 ≤ energy (unpack (Y 0))-size U ∧
    energy (unpack (Y 0))-size U ≤ (1+d)*D q₀*a (Y 0)^2 ∧
    ratio Y 0 ≤ (1+d)*q₀

theorem band_step (hd : 0 < d) (hd' : d ≤ 1) (he : 0 < η) (he' : 3000000*η^2 ≤ d/10^10)
    (hy : ToEnd η Y U) (hf : EveryFlip Y) (hl : 1/10^9 ≤ q₀) (hh : q₀ ≤ 1-2/10^9)
    (i : ℕ) (hc : |ratio Y i-q₀| ≤ d/10^20) :
    ratio Y i ≤ (1+d)*q₀ ∧
      (1-d)*D q₀*(a (Y i)^2-a (Y (i+1))^2) ≤
        energy (unpack (Y i))-energy (unpack (Y (i+1))) ∧
      energy (unpack (Y i))-energy (unpack (Y (i+1))) ≤
        (1+d)*D q₀*(a (Y i)^2-a (Y (i+1))^2) := by
  obtain ⟨h0,h1,h2⟩ := one_coeff hd hd' hl hh (by unfold ratio;positivity : 0 ≤ ratio Y i) hc
  have hu : size (u (Y (i+1))-u (Y i)) ≤ d/10^10*a (Y i)^2 := by
    rw [hy.1 i]
    have ht := pow_le_pow_left₀ (τ_nn he (Y i)) (τ_le he (le_refl |a (Y i)|)) 2
    rw [mul_pow,sq_abs] at ht
    linarith [mul_le_mul_of_nonneg_right he' (sq_nonneg (a (Y i))),size_cap he (Y i)]
  rw [energy_drop hy hf i,ratio_signed hy hf i]
  exact ⟨h0, by linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (a (Y i)))],
    by linarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (a (Y i))),
      size_ge (u (Y (i+1))-u (Y i)),sq_nonneg ‖u (Y (i+1))-u (Y i)‖]⟩

theorem band_of_ratios (hd : 0 < d) (hd' : d ≤ 1) (he : 0 < η) (he' : 3000000*η^2 ≤ d/10^10)
    (hy : ToEnd η Y U) (hf : EveryFlip Y) (hw : arc η U)
    (hc : ∀ i, |ratio Y i-(limitQ η U-1)| ≤ d/10^20) :
    band Y U (limitQ η U-1) d := by
  obtain ⟨hl,hh⟩ := arc_spec hw
  have h (i : ℕ) := band_step hd hd' he he' hy hf hl hh i (hc i)
  let q₁ := limitQ η U-1
  let V (b : ℝ) (i : ℕ) := energy (unpack (Y i))-b*a (Y i)^2
  have ht (b : ℝ) : Tendsto (V b) atTop (𝓝 (size U)) := by
    have hs : Continuous (fun W : Hidden => size W) := by unfold size;fun_prop
    have ha := hy.2.2.2.1.pow 2
    simpa only [V,energy_row,Function.comp_apply,zero_pow (by decide : 2≠0),mul_zero,add_zero,sub_zero]
      using ((((hs.tendsto U).comp hy.2.2.2.2).add ha).sub (ha.const_mul b))
  have h1 : Antitone (V ((1-d)*D q₁)) := by
    apply antitone_nat_of_succ_le
    intro i
    unfold V q₁;linarith [(h i).2.1]
  have h2 : Monotone (V ((1+d)*D q₁)) := by
    apply monotone_nat_of_le_succ
    intro i
    unfold V q₁;linarith [(h i).2.2]
  have hb := le_of_tendsto (ht ((1-d)*D q₁)) (Eventually.of_forall fun i => h1 (Nat.zero_le i))
  have hu := ge_of_tendsto (ht ((1+d)*D q₁)) (Eventually.of_forall fun i => h2 (Nat.zero_le i))
  unfold V q₁ at hb hu
  exact ⟨by linarith,by linarith,(h 0).1⟩

end MAIS.CoinLine.Parity
