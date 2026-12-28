module

public import LogRank.SquareSlotTilt

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {Z : Type} [Fintype Z] {d k s N : ℕ} {v f : Key Z d → ℝ} {X ε : ℝ}

theorem tilt_estimate (h : major v f N X) (hv : central v) (hf : en f ≤ 1)
    (he : 0 < ε) (hN : 1 ≤ amp N * ε) (hk : DegreeLE f k) (hd : k+k ≤ d)
    (hw : Window f v k N ε) (hs : 1 ≤ s) (hsk : s ≤ k) (j : ℕ) (hj : j ≤ N) :
    en (read (stage v j) f s)^2 ≤
      amp j * (absorbRate d / 2) * (basePrice d * ε + X^2 / price d s) := by
  have hs' : s+s ≤ d := by omega
  have hp := price_pos d s
  have ha := amp_pos j
  have hb := zero_le_one.trans (basePrice_ge d)
  let c := basePrice d * ε + X^2 / price d s
  have hc : 0 ≤ c := by unfold c; positivity
  have ht : en (read (stage v j) (concat f f) (s+s)) ≤ amp j * c := by
    apply (hw s hs hsk j hj).trans
    rw [mul_comm (basePrice d),mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) ha.le
  apply (read_lower (stage_probe v j).empty hk hd hs'
    (by positivity : 0 ≤ 130 * amp j * c) ht
    (fun p h' => h.discard hv hf he hN hs' p h' j hj)).trans_eq
  unfold absorbRate c
  ring

theorem tilt_peak (h : major v f N X) (hv : central v) (hf : en f ≤ 1)
    (he : 0 < ε) (hN : 1 ≤ amp N * ε) (hk : DegreeLE f k) (hd : k+k ≤ d)
    (hw : Window f v k N ε) (hs : 1 ≤ s) (hsk : s ≤ k) (j : ℕ) (hj : j ≤ N)
    (hp : tilt d s * en (read (stage v j) f s) = wt j * X) :
    X^2 ≤ price d s * basePrice d * ε := by
  have hi := tilt_estimate h hv hf he hN hk hd hw hs hsk j hj
  have hr : 2*X^2 ≤ price d s * (basePrice d * ε + X^2 / price d s) := by
    apply le_of_mul_le_mul_left _ (amp_pos j)
    calc
      _ = 2 * (tilt d s * en (read (stage v j) f s))^2 := by
        rw [hp,mul_pow,amp]
        ring
      _ = 2 * tilt d s ^ 2 * en (read (stage v j) f s)^2 := by rw [mul_pow,mul_assoc]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hi
        (by positivity : 0 ≤ 2 * tilt d s ^ 2)).trans_eq (by unfold price; ring)
  rw [mul_add,mul_div_cancel₀ _ (price_pos _ _).ne'] at hr
  linarith

def peakCap (d k : ℕ) := price d k * basePrice d

theorem peakCap_ge (d k : ℕ) : 1 ≤ peakCap d k :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (tilt_ge _ _)) (absorbRate_ge _))
    (basePrice_ge _)

theorem window_control (hv : central v) (hf : en f ≤ 1) (hz : f (empty Z d) = 0)
    (hk : DegreeLE f k) (hd : k+k ≤ d) (he : 0 < ε) (ht : Window f v k N ε)
    (hN : 1 ≤ amp N * ε) :
    ∃ X : ℝ, 0 ≤ X ∧ controlled v f N X ∧ X^2 ≤ peakCap d k * ε := by
  obtain ⟨X,hX,hx,s,_,j,hj,hp⟩ := maximum v f N
  refine ⟨X,hX,hx.weak,?_⟩
  have hz' (hy : en (read (stage v j) f s) = 0) : X^2 ≤ peakCap d k * ε := by
    rw [hy,mul_zero] at hp
    have hz'' := (mul_eq_zero.mp hp.symm).resolve_left (wt_pos j).ne'
    rw [hz'',zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (zero_le_one.trans (peakCap_ge _ _)) he.le
  by_cases hs : s = 0
  · apply hz'
    subst s
    rw [en_sum,Fintype.sum_unique,read_nil,hz,zero_pow (by decide : 2 ≠ 0)]
  by_cases hsk : k < s
  · apply hz'
    rw [read_degree _ (stage_probe _ _).empty f (fun _ h => hk _ (hsk.trans_le h))]
    exact zero_dotProduct _
  have hl := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (tilt_pos _ s).le (tilt_mono d (le_of_not_gt hsk)) 2)
    (zero_le_one.trans (absorbRate_ge d))
  exact (tilt_peak hx hv hf he hN hk hd ht (by omega) (by omega) j hj hp).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl
      (zero_le_one.trans (basePrice_ge _))) he.le)

end LogRank.Square
