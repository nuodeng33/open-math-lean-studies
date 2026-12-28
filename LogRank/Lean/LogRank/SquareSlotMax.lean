module

public import LogRank.SquareSlotWeights

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {Z : Type} [Fintype Z] {d s N a b : ℕ} {v f : Key Z d → ℝ}
    {X L : ℝ}

def major (v f : Key Z d → ℝ) (N : ℕ) (X : ℝ) : Prop :=
  ∀ s ≤ d, ∀ j ≤ N, tilt d s * en (read (stage v j) f s) ≤ wt j * X

theorem major.weak (h : major v f N X) : controlled v f N X := fun s hs j hj =>
  (le_mul_of_one_le_left (en_nn _) (tilt_ge _ _)).trans (h s hs j hj)

theorem maximum (v f : Key Z d → ℝ) (N : ℕ) :
    ∃ X : ℝ, 0 ≤ X ∧ major v f N X ∧
      ∃ s ≤ d, ∃ j ≤ N, tilt d s * en (read (stage v j) f s) = wt j * X := by
  let S := range (d+1) ×ˢ range (N+1)
  let w := fun z : ℕ × ℕ => tilt d z.1 * en (read (stage v z.2) f z.1) / wt z.2
  obtain ⟨⟨s,j⟩,he,hm⟩ := exists_max_image S w ⟨(0,0),by simp [S]⟩
  simp only [S,mem_product,mem_range,Nat.lt_succ_iff] at he
  refine ⟨w (s,j),div_nonneg (mul_nonneg (tilt_pos _ _).le (en_nn _)) (wt_pos j).le,
    ?_,s,he.1,j,he.2,?_⟩
  · intro t ht m hm'
    rw [mul_comm (wt m),← div_le_iff₀ (wt_pos _)]
    exact hm (t,m) (by simpa [S,Nat.lt_succ_iff] using And.intro ht hm')
  · change _ = wt j * (_ / wt j)
    rw [mul_div_cancel₀ _ (wt_pos j).ne']

theorem major.pair (h : major v f N X) (ha : a ≤ d) (hb : b ≤ d)
    (hl : 0 < L) (hg : L ≤ tilt d a * tilt d b) (m : ℕ) (hm : m ≤ N) :
    en (read (stage v m) f a) * en (read (stage v m) f b) ≤ amp m * (X^2/L) := by
  rw [← mul_div_assoc,le_div_iff₀ hl]
  refine (mul_le_mul_of_nonneg_left hg (mul_nonneg (en_nn _) (en_nn _))).trans ?_
  have hm' := h a ha m hm
  have hnn := (mul_nonneg (tilt_pos _ _).le (en_nn _)).trans hm'
  rw [mul_mul_mul_comm,mul_comm _ (tilt d a),mul_comm _ (tilt d b),amp,← mul_pow,sq]
  exact mul_le_mul hm' (h b hb m hm) (mul_nonneg (tilt_pos _ _).le (en_nn _)) hnn

def price (d s : ℕ) := tilt d s ^ 2 * absorbRate d
theorem price_pos (d s : ℕ) : 0 < price d s :=
  mul_pos (sq_pos_of_pos (tilt_pos _ _)) (zero_lt_one.trans_le (absorbRate_ge d))

theorem basePrice_ge (d : ℕ) : 1 ≤ basePrice d :=
  one_le_mul_of_one_le_of_one_le (routeFee_ge _) (fee_ge _)

theorem basePrice_sq (d : ℕ) : squareFee d ≤ basePrice d := by
  have hf : cutFee d ≤ fee d := by
    refine le_trans ?_ (le_mul_of_one_le_left (sq_nonneg (cutFee d)) (routeFee_ge d))
    rw [sq]
    exact le_mul_of_one_le_left (zero_le_one.trans (cutFee_ge d)) (cutFee_ge d)
  have ht : (d:ℝ)+1 ≤ routeFee d := by
    have hd := Nat.cast_nonneg (α := ℝ) d
    refine le_trans (by linarith : (d:ℝ)+1 ≤ 4*(d+1)) ?_
    simpa only [pow_one,routeFee] using
      pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ 4*(d+1)) (show 1 ≤ d+1 by omega)
  rw [basePrice,mul_comm]
  exact mul_le_mul hf ht (by positivity) (zero_le_one.trans (fee_ge _))

end LogRank.Square
