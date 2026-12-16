import ParitySnap
noncomputable section
namespace MAIS.CoinLine.Parity
open Finset Mixed Real

variable {η M₀ K W k M s σ T : ℝ} {Y : ℕ → State} {i j l r : ℕ} {S : State}

theorem chord_floor (h : Flat σ M s Y l r) (he : 0 < η) (hy : motion η Y)
    (hM : 0 < M) (hl : l ≤ r) :
    η^2*M^2*(meter Y r-meter Y l)^2/8 ≤ projD Y l r r-projD Y l r l := by
  have ht := sub_nonneg.mpr (meter_mono Y hl)
  have hd := distance_lower he hy hl h.signs (fun i hi hi' => (h.band i hi hi').1)
  have hn : 0 ≤ η*M/2*(meter Y r-meter Y l) := by positivity
  have hu := (pow_le_pow_left₀ hn (h.travel he hl).1 2).trans hd
  have hh : projD Y l r r-projD Y l r l = size (u (Y r)-u (Y l)) := by
    simp only [size,projD,dot,Prod.fst_sub,Prod.snd_sub]
    ring
  rw [hh]
  linarith only [hu]

theorem slope_marker (h : Flat σ M s Y l r) (he : 0 < η) (hy : motion η Y)
    (hM : 0 < M) (hl : l ≤ r) (ht : 0 < meter Y r-meter Y l) :
    ∃ i, l ≤ i ∧ i < r ∧
      η^2*M^2*(meter Y r-meter Y l)/16*R (Y i) < projD Y l r (i+1) - projD Y l r i := by
  by_contra! hb
  let D := η^2*M^2*(meter Y r-meter Y l)/16
  have h₁ : projD Y l r r-projD Y l r l ≤ D*meter Y r - D*meter Y l := by
    apply chain_le (f:=projD Y l r) (g:=fun i => D*meter Y i) hl
    intro i hi hi'
    rw [←mul_sub,meter_inc]
    exact hb i hi hi'
  unfold D at h₁
  have hh : 0 < η^2*M^2*(meter Y r-meter Y l)^2 := by positivity
  linarith only [h₁,hh,chord_floor h he hy hM hl]

theorem chord_upper (h : Flat σ M s Y l r) (he : 0 < η) (hy : motion η Y)
    (hM : 0 < M) (hi : l ≤ i) (hi' : i < r) :
    projD Y l r (i+1)-projD Y l r i ≤ 2000000*η^2*M^2*(meter Y r-meter Y l)*R (Y i) := by
  have ht := sub_nonneg.mpr (meter_mono Y (hi.trans hi'.le))
  have hv : ∀ v : Site, |g (u (Y r)-u (Y l)) v| ≤ 2000000*(η*M*(meter Y r-meter Y l)) := by
    intro v
    apply le_trans _ (h.travel2 he hy (hi.trans hi'.le) le_rfl le_rfl (hi.trans hi'.le) v)
    apply le_of_eq
    congr 1
    simp only [g,gate,Prod.fst_sub,Prod.snd_sub]
    ring
  unfold projD
  rw [hy,jet_step,jet_lit]
  apply le_trans (le_abs_self _)
  apply le_trans (axis_cap he _ (fun v => g (u (Y r)-u (Y l)) v) hv)
  unfold τ
  have hv' : 0 ≤ η^2*M*(meter Y r-meter Y l) := by positivity
  linarith only [mul_le_mul_of_nonneg_right (h.band i hi hi').2.2
    (mul_nonneg hv' (R_nn (Y i)))]

structure Scales (M₀ K W σ : ℝ) : Prop where
  base : 1 ≤ M₀
  big : 10000000000000000*M₀^2 ≤ W
  Wpos : 1 ≤ W
  Kpos : 0 < K
  Klarge : 100000000+debit W ≤ K*(runway/32)
  tiny : 0 < σ
  half : σ ≤ 1/2
  atol : 14000000*K*σ ≤ 1
  rtol : 14000000*σ ≤ runway/32

structure GoodSpan (η M s σ W : ℝ) (Y : ℕ → State) (l r : ℕ) : Prop where
  flat : Flat σ M s Y l r
  rich : Drift.Rich σ (meter Y) (paint Y) l r
  travel : 2000000*η*M^2*(meter Y r-meter Y l) ≤ σ
  small : 2000000*W*η*(meter Y r-meter Y l) ≤ 1
  len : l ≤ r
  Mpos : 0 < M
  meterPos : 0 < meter Y r-meter Y l

theorem plus_light (hh : Scales M₀ K W σ) (h : GoodSpan η M s σ W Y l r)
    (he : 0 < η) (hy : motion η Y)
    (hu : adjust η Y l r ≤ runway/32*η*M^2*(meter Y r-meter Y l)) :
    -(M^2*(meter Y r-meter Y l)) ≤ K/η*adjust η Y l r ∧
    ∃ i, l ≤ i ∧ i < r ∧ R (Y i) < runway := by
  have hm := h.Mpos
  have ht := h.meterPos
  obtain ⟨i,hi,hi',hstep⟩ := slope_marker h.flat he hy hm h.len ht
  have h0 := hstep.trans_le (projD_est h.flat he hy hm hh.tiny h.rich h.travel hi hi')
  have h1 : 0 < adjust η Y l r+14000000*σ*η*M^2*(meter Y r-meter Y l) := by
    apply pos_of_mul_pos_right _ he.le
    have hx : 0 ≤ η^2*M^2*(meter Y r-meter Y l)/16 := by positivity
    linarith only [h0,mul_nonneg hx (R_nn (Y i))]
  refine ⟨?_,i,hi,hi',?_⟩
  · rw [div_mul_eq_mul_div,le_div_iff₀ he]
    linarith only [mul_pos hh.Kpos h1,mul_le_mul_of_nonneg_right hh.atol
      (by positivity : 0 ≤ η*M^2*(meter Y r-meter Y l))]
  · apply lt_of_mul_lt_mul_left _ (show 0 ≤ η^2*M^2*(meter Y r-meter Y l)/16 by positivity)
    linarith only [h0,mul_le_mul_of_nonneg_left hu he.le,mul_le_mul_of_nonneg_right hh.rtol
      (by positivity : 0 ≤ η^2*M^2*(meter Y r-meter Y l))]

end MAIS.CoinLine.Parity
