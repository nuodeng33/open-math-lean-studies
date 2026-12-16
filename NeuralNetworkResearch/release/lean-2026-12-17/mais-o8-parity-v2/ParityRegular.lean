import ParityWork

noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter Real
open scoped Topology

structure Smooth (M₀ K W k η : ℝ) : Prop where
  base : 1 ≤ M₀
  km : 0 < K
  wm : 1 ≤ W
  pen : 4000000*K ≤ k
  tiny : K*η*k ≤ 1/2
  quad : 4000000000000*K*η*M₀^2 ≤ 1
  step : 0 < η

variable {M₀ K W k η : ℝ}

theorem Smooth.kpos (h : Smooth M₀ K W k η) : 0 < k := by linarith [h.pen,h.km]

def regularI (h : Smooth M₀ K W k η) (S : State) :=
  imbalance S-K*η*env h.kpos S - W/2*η*(a S)^2

def bonus (W : ℝ) (S : State) := (G S)^2/4 + W*(a S*G S)
def payout (K W η : ℝ) (S : State) := K*J η S/η + bonus W S

theorem envelope_error (h : Smooth M₀ K W k η) (S : State) (hS : |a S| ≤ M₀) :
    K*η*J η S ≤ K*η*(env h.kpos (update L eps η S)-env h.kpos S)
      + (η*G S)^2/2 + 2*(τ η S)^2 := by
  have he := h.step
  have hK := h.km
  have ht := τ_nn he S
  have hp := mul_le_mul_of_nonneg_right h.tiny (sq_nonneg (η*G S))
  have ha : 4000000*K*|anchor h.kpos S-a S| ≤ |G S| :=
    (mul_le_mul_of_nonneg_right h.pen (abs_nonneg _)).trans ((anchor_ok h.kpos S).near h.kpos).2
  have hb := mul_le_mul_of_nonneg_left ha (mul_nonneg he.le ht)
  have hq : 4000000000000*K*η*(a S)^2 ≤ 1 := by
    rw [←sq_abs]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hS 2)
      (by positivity : 0 ≤ 4000000000000*K*η)).trans h.quad
  have hc := mul_le_mul_of_nonneg_right hq (sq_nonneg (τ η S))
  have hd : η*τ η S*|G S| ≤ (η*G S)^2/4+(τ η S)^2 := by
    have hu := sq_nonneg (η*|G S| -2*τ η S)
    rw [sub_sq,mul_pow,sq_abs] at hu
    linarith
  linarith only [hp,hb,hc,hd,mul_le_mul_of_nonneg_left (envelope_move he h.kpos S)
    (mul_nonneg hK.le he.le)]

theorem regular_step (h : Smooth M₀ K W k η) (S : State) (hS : |a S| ≤ M₀) :
    regularI h (update L eps η S) - regularI h S + (τ η S)^2 +
      η^2*(payout K W η S + (G S)^2/4) ≤ 3000010*η^2*(a S)^2*R S := by
  have he := h.step
  have hh := envelope_error h S hS
  have hb := imbalance_residual he S
  have hw : 0 ≤ W := by linarith [h.wm]
  have hn : 0 ≤ W*η*(η*G S)^2 := mul_nonneg (mul_nonneg hw he.le) (sq_nonneg _)
  have hτ : (τ η S)^2 ≤ η^2*(a S)^2*R S := by
    rw [τ,mul_pow,mul_pow,sq_abs]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [sq]
    exact mul_le_of_le_one_right (R_nn S) (R_le S)
  have hu : η^2*(K*J η S/η)=K*η*J η S := by rw [sq,mul_assoc,mul_div_cancel₀ _ he.ne'];ring
  unfold regularI payout bonus
  rw [G_step,mul_add (η^2),mul_add (η^2),hu]
  linarith only [hb,hh,hτ,hn,sq_nonneg (τ η S)]

def debit (W : ℝ) := (W+1)^2 / unitFee
theorem debit_nn (W : ℝ) : 0 ≤ debit W := div_nonneg (sq_nonneg _) fee_pos.le

theorem bonus_lower (hw : 1 ≤ W) (S : State) :
    |a S*G S| - debit W*(a S)^2*R S ≤ bonus W S := by
  unfold bonus
  rcases le_total 0 (a S*G S) with h|h
  · rw [abs_of_nonneg h]
    linarith [mul_le_mul_of_nonneg_right hw h,mul_nonneg (mul_nonneg (debit_nn W)
      (sq_nonneg (a S))) (R_nn S),sq_nonneg (G S)]
  · rw [abs_of_nonpos h]
    by_cases hl : unitFee ≤ R S
    · have hh := mul_le_mul_of_nonneg_left hl (mul_nonneg (debit_nn W) (sq_nonneg (a S)))
      rw [mul_right_comm, debit,div_mul_cancel₀ _ fee_pos.ne'] at hh
      unfold debit
      linarith only [hh,sq_nonneg (G S+2*(W+1)*a S)]
    obtain ⟨s,hs⟩ := pick_sign S
    have hc : Capped s S 0 := by_contra fun hn => hl (wrong_mass hs hn)
    have hu := wrong_upper le_rfl hc
    have hz : 0 ≤ s*G S := by rw [P_diff hs.1];linarith [P_nn s S]
    have hh : 0 ≤ a S*G S := by rw [hs.2,mul_right_comm];exact mul_nonneg hz (abs_nonneg _)
    linarith only [h,hh,mul_nonneg (mul_nonneg (debit_nn W) (sq_nonneg (a S))) (R_nn S),
      sq_nonneg (G S),mul_nonneg (show 0 ≤ W by linarith) hh]

def cost (K W : ℝ) := 3000010+2000000*K+debit W

theorem cost_pos (hK : 0 < K) (W : ℝ) : 0 < cost K W := by
  unfold cost
  linarith [debit_nn W]

theorem payout_lower (he : 0 < η) (hK : 0 < K) (hW : 1 ≤ W) (S : State) :
    |a S*G S| - (cost K W-3000010)*(a S)^2*R S ≤ payout K W η S := by
  have hj : -(2000000*K*(a S)^2*R S) ≤ K*J η S/η := by
    rw [le_div_iff₀ he]
    linarith only [mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (J_abs he S)) hK.le]
  unfold cost payout
  linarith only [hj,bonus_lower hW S]

end MAIS.CoinLine.Parity
