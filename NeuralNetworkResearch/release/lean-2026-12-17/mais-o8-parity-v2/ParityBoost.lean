import ParityMarker

noncomputable section
namespace MAIS.CoinLine.Parity
open Finset Mixed Real
variable {η M₀ K W k M s σ T : ℝ} {Y : ℕ → State} {i j l r : ℕ}

theorem cap_heavy (hh : Scales M₀ K W σ) (h : GoodSpan η M s σ W Y l r)
    (he : 0 < η) (hy : motion η Y)
    (hu : adjust η Y l r ≤ runway/32*η*M^2*(meter Y r-meter Y l))
    (hi : l ≤ i) (hi' : i < r) (hiR : runway ≤ R (Y i)) :
    projD Y l r (i+1)-projD Y l r i ≤
      η^2*M^2*(meter Y r-meter Y l)/16*R (Y i) := by
  have hn := mul_nonneg (sq_nonneg η)
    (mul_nonneg (sq_nonneg M) h.meterPos.le)
  linarith only [projD_est h.flat he hy h.Mpos hh.tiny h.rich h.travel hi hi',
    mul_le_mul_of_nonneg_left hu he.le,mul_le_mul_of_nonneg_right hh.rtol hn,
    mul_le_mul_of_nonneg_right hiR hn]

theorem chord_allowance (hh : Scales M₀ K W σ) (h : GoodSpan η M s σ W Y l r)
    (he : 0 < η) (hy : motion η Y) (hm : M ≤ M₀)
    (hu : adjust η Y l r ≤ runway/32*η*M^2*(meter Y r-meter Y l))
    (hj : l ≤ j) (hj' : j < r) (hr : R (Y j) < runway)
    (hi : l ≤ i) (hi' : i < r) :
    1000000000*(projD Y l r (i+1)-projD Y l r i) ≤
      η^2*(meter Y r-meter Y l)*(63000000*M^2*R (Y i)+bonus W (Y i)) := by
  have hw : 0 ≤ W := by linarith [hh.Wpos]
  have hn := mul_nonneg (sq_nonneg η) h.meterPos.le
  have hp := mul_nonneg (sq_nonneg M) (R_nn (Y i))
  rcases lt_or_ge (R (Y i)) runway with hli|hhi
  · have h1 := light_pay (h.flat.band i hi hi').1 hli
    have h2 : 2000000000000000*M^2*R (Y i) ≤ bonus W (Y i) := by
      have hq := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.Mpos.le hm 2)
        (by norm_num : (0:ℝ) ≤ 10000000000000000)).trans hh.big
      unfold bonus
      linarith only [sq_nonneg (G (Y i)),mul_le_mul_of_nonneg_left h1 hw,
        mul_le_mul_of_nonneg_right hq (R_nn (Y i)),hp]
    linarith only [chord_upper h.flat he hy h.Mpos hi hi',
      mul_le_mul_of_nonneg_left h2 hn,mul_nonneg hn hp]
  · have h1 := flat_wrong h.flat he hy hi hi' hj hj' hr h.Mpos hw h.small
    linarith only [cap_heavy hh h he hy hu hi hi' hhi,
      mul_le_mul_of_nonneg_left h1 hn,mul_nonneg hn hp]

theorem bonus_boost (hh : Scales M₀ K W σ) (h : GoodSpan η M s σ W Y l r)
    (he : 0 < η) (hy : motion η Y) (hm : M ≤ M₀)
    (hu : adjust η Y l r ≤ runway/32*η*M^2*(meter Y r-meter Y l))
    (hj : l ≤ j) (hj' : j < r) (hr : R (Y j) < runway) :
    62000000*M^2*(meter Y r-meter Y l) ≤ running (bonus W) Y r-running (bonus W) Y l := by
  let F := fun n => 1000000000*projD Y l r n
  let B := η^2*(meter Y r-meter Y l)
  let D := fun n => B*(63000000*M^2*meter Y n+running (bonus W) Y n)
  have hb : 0 < B := mul_pos (pow_pos he _) h.meterPos
  have hs : F r-F l ≤ D r-D l := by
    apply chain_le (f:=F) (g:=D) h.len
    intro i hi hi'
    unfold F D
    rw [←mul_sub,←mul_sub,add_sub_add_comm,←mul_sub,meter_inc,running_step]
    exact chord_allowance hh h he hy hm hu hj hj' hr hi hi'
  apply le_of_mul_le_mul_left _ hb
  unfold F D B at hs
  unfold B
  linarith only [hs,chord_floor h.flat he hy h.Mpos h.len]

theorem payout_split (_he : 0 < η) (K W : ℝ) (Y : ℕ → State) (l r : ℕ) :
    running (payout K W η) Y r-running (payout K W η) Y l =
      K/η*adjust η Y l r+(running (bonus W) Y r-running (bonus W) Y l) := by
  have hh (n : ℕ) : running (payout K W η) Y n = K/η*running (J η) Y n+running (bonus W) Y n := by
    rw [running,running,running,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [payout,div_mul_eq_mul_div]
  rw [hh,hh,adjust,add_sub_add_comm,←mul_sub]

theorem payout_good (hh : Scales M₀ K W σ) (h : GoodSpan η M s σ W Y l r)
    (he : 0 < η) (hy : motion η Y) (hm : M ≤ M₀) :
    60000000*M^2*(meter Y r-meter Y l) ≤
      running (payout K W η) Y r-running (payout K W η) Y l := by
  rw [payout_split he]
  have hx := mul_nonneg (sq_nonneg M) h.meterPos.le
  rcases le_total (adjust η Y l r) (runway/32*η*M^2*(meter Y r-meter Y l)) with hu|hu
  · obtain ⟨ha,j,hj,hj',hr⟩ := plus_light hh h he hy hu
    linarith only [bonus_boost hh h he hy hm hu hj hj' hr,ha,hx]
  · have h1 : -(debit W*M^2)*(meter Y r-meter Y l) ≤ running (bonus W) Y r-running (bonus W) Y l := by
      rw [mul_sub]
      apply chain_le (f:=fun n => -(debit W*M^2)*meter Y n) (g:=running (bonus W) Y) h.len
      intro i hi hi'
      rw [←mul_sub,meter_inc,running_step]
      linarith only [bonus_lower hh.Wpos (Y i),abs_nonneg (a (Y i)*G (Y i)),
        mul_le_mul_of_nonneg_left (Ceiling.avg (h.flat.band i hi hi').2.2) (debit_nn W)]
    have h2 : (100000000+debit W)*M^2*(meter Y r-meter Y l) ≤ K/η*adjust η Y l r := by
      rw [div_mul_eq_mul_div,le_div_iff₀ he]
      linarith only [mul_le_mul_of_nonneg_left hu hh.Kpos.le,
        mul_le_mul_of_nonneg_right hh.Klarge (mul_nonneg he.le hx)]
    linarith only [h1,h2,hx]

end MAIS.CoinLine.Parity
