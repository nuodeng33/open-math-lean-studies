import ParityBoost

noncomputable section
namespace MAIS.CoinLine.Parity
open Finset Mixed Real
variable {η M₀ K W k M s σ T : ℝ} {Y : ℕ → State} {i j l r : ℕ}

def pay (K W η M : ℝ) (Y : ℕ → State) (i : ℕ) :=
  running (payout K W η) Y i/M^2 - 4000000*meter Y i

theorem meter_pos (hy : motion η Y) (hr : Reverses Y) (hl : i < j) :
    0 < meter Y j-meter Y i := by
  have hp : 0 < meter Y (i+1)-meter Y i := by
    rw [meter_inc]
    exact sum_pos (fun e _ => β_pos _ e) (reversal_live hy hr i)
  exact hp.trans_le (sub_le_sub (meter_mono Y (show i+1 ≤ j from hl)) le_rfl)

theorem pay_regular (h : Smooth M₀ K W k η) (hh : Scales M₀ K W σ)
    (hy : motion η Y) (hr : Reverses Y) (hM : 0 < M) (hm : M ≤ M₀) (hf : Flat σ M s Y l r)
    (hu : 2000000*η*M₀^2*(meter Y r-meter Y l) ≤ σ)
    (hv : 2000000*W*η*(meter Y r-meter Y l) ≤ 1) :
    Drift.Regular σ 1 (cost K W+4000000) (meter Y) (pay K W η M Y) (paint Y) 1 l r where
  mono := meter_mono Y
  m0 := zero_le_one
  step i _ _ := (meter_inc Y i).trans_le (R_le _)
  rough i j hi hij hj := by
    have hb : Ceiling M Y i j := fun n hn hn' => ((hf.sub hi hj).band n hn hn').2.2
    have h1 := payout_rough h hij hb
    have h2 : -(cost K W)*(meter Y j-meter Y i) ≤
        running (payout K W η) Y j/M^2-running (payout K W η) Y i/M^2 := by
      rw [←sub_div,le_div_iff₀ (by positivity)]
      linarith only [h1]
    unfold pay
    linarith only [h2]
  gain i j hi hij hj hp := by
    rcases hij.eq_or_lt with e|hh'
    · rw [e];simp
    have hm' := sub_le_sub (meter_mono Y hj) (meter_mono Y hi)
    have he := h.step
    have hW : 0 < W := by linarith [h.wm]
    have hs : GoodSpan η M s σ W Y i j := by
      refine ⟨hf.sub hi hj,hp,?_,?_,hh'.le,hM,meter_pos hy hr hh'⟩
      · exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM.le hm 2)
          (by positivity : 0 ≤ 2000000*η)) hm' (meter_pos hy hr hh').le
            (by positivity)).trans hu
      · exact (mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ 2000000*W*η)).trans hv
    have h1 := payout_good hh hs he hy hm
    have h2 : 60000000*(meter Y j-meter Y i) ≤
        running (payout K W η) Y j/M^2-running (payout K W η) Y i/M^2 := by
      rw [←sub_div,le_div_iff₀ (by positivity)]
      linarith only [h1]
    unfold pay
    linarith only [h2,hs.meterPos]

def Pays (K W σ T : ℝ) :=
  ∀ (t f : ℕ → ℝ) (z : ℕ → Finset Site) (m : ℝ) (l r : ℕ), l ≤ r →
    Drift.Regular σ 1 (cost K W+4000000) t f z m l r →
    -T*m ≤ f r - f l

theorem pays_exists (hh : Scales M₀ K W σ) : ∃ T : ℝ, 0 < T ∧ Pays K W σ T := by
  have hB : 0 ≤ cost K W+4000000 := by linarith only [cost_pos hh.Kpos W]
  obtain ⟨c,hc,T,hT,hu⟩ := Drift.drift (Finset Site) hh.tiny (by norm_num : (0:ℝ) < 1) hB
  refine ⟨T,hT,?_⟩
  intro t f z m l r hl h
  linarith only [hu t f z m l r hl h,mul_nonneg hc.le (sub_nonneg.mpr (h.mono hl))]

theorem reserve_long (h : Smooth M₀ K W k η) (hh : Scales M₀ K W σ)
    (hy : motion η Y) (ha : ∀ n, a (Y n) ≠ 0) (hr : Reverses Y)
    (hT : 0 < T) (hp : Pays K W σ T) (ht : η ≤ 1)
    (hf : 8*η*cost K W*(T+1) ≤ σ)
    (hu : 2000000*η*M₀^2*(T+1) ≤ σ)
    (hv : 2000000*W*η*(T+1) ≤ 1)
    (hl : l ≤ r) (hb : LowRun M₀ Y l r)
    (hd : T ≤ meter Y r-meter Y l) (hg : meter Y r-meter Y l ≤ T+1) :
    reserve h Y r ≤ reserve h Y l := by
  have he := h.step
  have hW : 0 < W := by linarith [h.wm]
  have hl' : l < r := lt_of_le_of_ne hl (by rintro rfl;linarith)
  by_contra! bad
  obtain ⟨M,s,hM,hm,h1⟩ := flat_of_bad h hy ha hl' hb hg ht hh.half hf bad
  have h2 := pay_regular h hh hy hr hM hm h1
    ((mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 2000000*η*M₀^2)).trans hu)
    ((mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 2000000*W*η)).trans hv)
  have h3 := hp _ _ _ _ _ _ hl h2
  unfold pay at h3
  have h4 : 3000010*M^2*(meter Y r-meter Y l) ≤
      running (payout K W η) Y r-running (payout K W η) Y l := by
    rw [sub_sub_sub_comm,←sub_div] at h3
    have hq : 3000010*(meter Y r-meter Y l) ≤
        (running (payout K W η) Y r-running (payout K W η) Y l)/M^2 := by
      linarith only [h3,hd,hT]
    linarith only [(le_div_iff₀ (by positivity)).mp hq]
  have hv' : Ceiling M Y l r := fun i hi hi' => (h1.band i hi hi').2.2
  exact not_le.mpr (sub_pos.mpr bad)
    ((reserve_le h hy hl hv' hm).trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr h4)))

end MAIS.CoinLine.Parity
