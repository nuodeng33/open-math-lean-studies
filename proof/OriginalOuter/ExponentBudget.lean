module

public import OriginalOuter.TwoSharing

@[expose] public section
namespace MultiplicationBudget.OriginalOuter
open ActivationBudget
noncomputable section

def q0 (P K : ℝ) : ℕ := ⌈(2:ℝ)^64*P/K⌉₊

lemma q0_le_q1 {P B K : ℝ} (hK : 0 < K) (hPB : P ≤ B) :
    q0 P K ≤ ⌈(2:ℝ)^64*B/K⌉₊ := by
  unfold q0
  exact Nat.ceil_mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPB (by positivity)) hK.le)

lemma ceil_rate_bound {X K : ℝ} (hK : 0 < K) (hX : K ≤ X) :
    (⌈(2:ℝ)^64*X/K⌉₊:ℝ) ≤ ((2:ℝ)^64+1)*(X/K) := by
  have hp : 0 < X := hK.trans_le hX
  have hratio : 1 ≤ X/K := (le_div_iff₀ hK).mpr (by simpa using hX)
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ (2:ℝ)^64*X/K by positivity)
  calc
    _ ≤ (2:ℝ)^64*X/K+1 := hceil.le
    _ ≤ _ := by
      rw [show (2:ℝ)^64*X/K = (2:ℝ)^64*(X/K) by ring]
      linarith

/-- Original 16(q0 α0+q1 α1) exponent allocation.
The same source Pi contributes to both mixtures; B is the actual
log-weight total, not an unrelated residual-copy mass. -/
theorem exponent_fit (P B K Pi L h : ℝ)
    (hK : 0 < K) (hP : K ≤ P) (hPB : P ≤ B)
    (hPi : 0 ≤ Pi) (hsize : Pi ≤ 2*L*K) (hL : 2 ≤ L)
    (hh : (2:ℝ)^71*L*logTwo L ≤ h) :
    16*(q0 P K:ℝ)*(Pi/P) +
      16*(⌈(2:ℝ)^64*B/K⌉₊:ℝ)*(Pi*logTwo L/B) ≤ h := by
  have hp : 0 < P := hK.trans_le hP
  have hb : 0 < B := hp.trans_le hPB
  have hl : 1 ≤ logTwo L := logTwo_ge_one hL
  have hl₀ : 0 ≤ logTwo L := by linarith
  have ha := ceil_rate_bound hK hP
  have hc := ceil_rate_bound hK (hP.trans hPB)
  have hs₀ : (q0 P K:ℝ)*(Pi/P) ≤ ((2:ℝ)^64+1)*(Pi/K) := by
    exact (mul_le_mul_of_nonneg_right ha (div_nonneg hPi hp.le)).trans_eq
      (by field_simp)
  have hs₁ : (⌈(2:ℝ)^64*B/K⌉₊:ℝ)*(Pi*logTwo L/B) ≤ ((2:ℝ)^64+1)*(Pi*logTwo L/K) := by
    exact (mul_le_mul_of_nonneg_right hc (div_nonneg (mul_nonneg hPi hl₀) hb.le)).trans_eq
      (by field_simp)
  calc
    _ ≤ 16*(((2:ℝ)^64+1)*(Pi/K))+16*(((2:ℝ)^64+1)*(Pi*logTwo L/K)) := by
      rw [mul_assoc,mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left hs₀ (by norm_num)) (mul_le_mul_of_nonneg_left hs₁ (by norm_num))
    _ = 16*((2:ℝ)^64+1)*(Pi/K)*(1+logTwo L) := by ring
    _ ≤ 16*((2:ℝ)^64+1)*(2*L)*(1+logTwo L) := by
      have hdiv : Pi/K ≤ 2*L := (div_le_iff₀ hK).mpr (by simpa [mul_assoc] using hsize)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (by positivity)) (by linarith)
    _ ≤ (2:ℝ)^71*L*logTwo L := by
      have hL₀ : 0 ≤ L := by linarith
      have hl' : 1+logTwo L ≤ 2*logTwo L := by linarith
      have he : 16*((2:ℝ)^64+1)*(2*L)*(1+logTwo L) ≤
          16*((2:ℝ)^64+1)*(2*L)*(2*logTwo L) :=
        mul_le_mul_of_nonneg_left hl' (by positivity)
      refine he.trans ?_
      have hn : 64*((2:ℝ)^64+1) ≤ (2:ℝ)^71 := by norm_num
      calc
        _ = (64*((2:ℝ)^64+1))*(L*logTwo L) := by ring
        _ ≤ (2:ℝ)^71*(L*logTwo L) := mul_le_mul_of_nonneg_right hn (mul_nonneg hL₀ hl₀)
        _ = _ := by ring
    _ ≤ _ := hh

end
end MultiplicationBudget.OriginalOuter
