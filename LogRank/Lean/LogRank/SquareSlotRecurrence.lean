module

public import LogRank.SquareSlotDiscard

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {Z : Type} [Fintype Z] {d k s N : ℕ} {v f : Key Z d → ℝ}
    {X A ε : ℝ}

def squareFee (d : ℕ) : ℝ := cutFee d * (d+1)
def stepFee (d : ℕ) : ℝ := 2 * (squareFee d + (3^d:ℝ)^2 * (130 * fee d))

theorem squareFee_ge (d : ℕ) : 1 ≤ squareFee d :=
  one_le_mul_of_one_le_of_one_le (cutFee_ge _) (by simp)

theorem stepFee_ge (d : ℕ) : 1 ≤ stepFee d := by
  have h : 0 ≤ fee d := zero_le_one.trans (fee_ge d)
  unfold stepFee
  nlinarith only [squareFee_ge d,
    mul_nonneg (sq_nonneg ((3:ℝ)^d)) (mul_nonneg (by norm_num : (0:ℝ) ≤ 130) h)]

theorem square_bound (hf : en f ≤ 1) (he : 0 < ε) (ht : Tiny f v ε)
    (j n : ℕ) (hn : 1 ≤ n) (hd : n ≤ d) :
    en (read (stage v j) (concat f f) n) ≤ squareFee d * amp j * ε := by
  have hh := stage_probe v j
  have hj := amp_ge j
  rcases le_total (amp j * ε) 1 with hw|hw
  · obtain ⟨C,hc,ho⟩ := hh.factor
    have hl := ht n hn hd C (amp j) hj ho (hc.symm ▸ hh.short)
    rw [hc] at hl
    rw [mul_assoc]
    apply hl.trans
    rw [mul_comm ε,sq]
    exact mul_le_mul_of_nonneg_right (hw.trans (squareFee_ge d))
      (mul_nonneg (amp_pos _).le he.le)
  have hc := (concat_cost f f).trans (mul_le_of_le_one_right (by positivity)
    ((mul_le_of_le_one_right (en_nn f) hf).trans hf))
  have hb : en (read (stage v j) (concat f f) n) ≤ squareFee d :=
    (read_bound hh.short _ _).trans (mul_le_mul
      (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hd) hc
      (en_nn _) (zero_le_one.trans (cutFee_ge _)))
  rw [mul_assoc]
  exact hb.trans (le_mul_of_one_le_right (zero_le_one.trans (squareFee_ge _)) hw)

theorem step_estimate (hv : central v) (hf : en f ≤ 1) (hz : f (empty Z d) = 0)
    (hk : DegreeLE f k) (hd : k+k ≤ d) (he : 0 < ε) (ht : Tiny f v ε)
    (hN : 1 ≤ wt N * ε) (hX : 0 ≤ X) (hA : 0 ≤ A)
    (hx : controlled v f N X) (ha : higher v f N s A)
    (j : ℕ) (hj : j ≤ N) :
    en (read (stage v j) f s)^2 ≤ amp j * (stepFee d * (ε+X*A)) := by
  have hj0 := amp_pos j
  have hL : 0 ≤ stepFee d := zero_le_one.trans (stepFee_ge d)
  have hz' := (stage_probe v j).empty
  by_cases hs : s = 0
  · subst s
    rw [en_sum,Fintype.sum_unique,read_nil,hz]
    simpa only [zero_pow (by decide : 2 ≠ 0)] using
      (show (0:ℝ) ≤ amp j * (stepFee d * (ε+X*A)) by positivity)
  by_cases hsk : k < s
  · rw [read_degree _ hz' f (fun _ h => hk _ (hsk.trans_le h))]
    simp only [en,zero_dotProduct,zero_pow (by decide : 2 ≠ 0)]
    positivity
  have hh : s+s ≤ d := by omega
  have hf0 : 0 ≤ fee d := zero_le_one.trans (fee_ge d)
  have hb : 0 ≤ 130 * fee d * amp j * (ε+X*A) := by positivity
  have hq := (square_bound hf he ht j (s+s) (by omega) hh).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hX hA))
      (mul_nonneg (zero_le_one.trans (squareFee_ge _)) hj0.le))
  refine (read_lower hz' hk hd hh hb hq
    (fun p hp => discard hv hf he hN hX hA hx ha hh p hp j hj)).trans_eq ?_
  unfold stepFee
  ring

end LogRank.Square
