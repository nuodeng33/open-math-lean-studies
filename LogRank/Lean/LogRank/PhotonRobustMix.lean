module

public import LogRank.PhotonRobustTrace

/-! An information lower bound for any split with a common directional
gap and two branch averages of the reverse energy. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Photon

open Matrix Real StatePick
open scoped Classical
variable {I : Type} [Fintype I] {A B D : Matrix I I ℝ}
variable {a κ δ p : ℝ}

private theorem robust_dom (U : View D) (hb : B = p • A + (1-p) • D)
    (hp : 0 < p) (hp' : p ≤ 1) : ∃ c : ℝ, (c • B - A).PosSemidef := by
  have hd : D.PosSemidef := by rw [U.eq]; exact Angle.build_pos U.O U.nn
  refine ⟨p⁻¹, ?_⟩
  rw [hb, smul_add, smul_smul, inv_mul_cancel₀ hp.ne', one_smul, add_sub_cancel_left]
  exact (hd.smul (sub_nonneg.mpr hp')).smul (inv_nonneg.mpr hp.le)

private theorem robust_trace (hb : B = p • A + (1-p) • D) (H : Matrix I I ℝ) :
    (B * H).trace = p * (A * H).trace + (1-p) * (D * H).trace := by
  rw [hb, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, trace_add,
    trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]

theorem robust_mix (V : View A) (U : View D) (W : View B) (G : Matrix I I ℝ)
    (ha : 0 < a) (hk : 0 < κ) (hd : κ^2/a ≤ δ) (hδ : δ < 1)
    (hp : 0 < p) (hp' : p < 1) (hA : A.trace = 1) (hD : D.trace = 1)
    (hb : B = p • A + (1-p) • D)
    (hg : κ ≤ (A * G).trace - (D * G).trace)
    (hu : (A * (G * Gᵀ)).trace ≤ a) (hu' : (D * (G * Gᵀ)).trace ≤ a)
    (hv : (B * (Gᵀ * G)).trace ≤ a * δ) :
    κ^2 * p * (1-p) / a * (log (1/δ) - 1) ≤
      p * V.val + (1-p) * U.val - W.val := by
  have hq := sub_pos.mpr hp'
  have hB : B.trace = 1 := by
    rw [hb, trace_add, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, hA, hD]
    ring
  have he {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) : (x*κ)^2 / a ≤ δ := by
    have h₀ : x*κ ≤ κ := mul_le_of_le_one_left hk.le hx'
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_pos hx hk).le h₀ 2) ha.le).trans hd
  have h₀ : (1-p)*κ ≤ (A*G).trace - (B*G).trace := by
    rw [robust_trace hb]
    linarith only [mul_le_mul_of_nonneg_left hg hq.le]
  have h₁ := directional V W G ha (mul_pos hq hk) (he hq (by linarith only [hp]))
    hδ hA hB (robust_dom U hb hp hp'.le) h₀ hu hv
  have hr : B = (1-p) • D + (1-(1-p)) • A := by rw [sub_sub_cancel, add_comm, ← hb]
  have ht : p*κ ≤ (D * -G).trace - (B * -G).trace := by
    rw [Matrix.mul_neg, Matrix.mul_neg, trace_neg, trace_neg, robust_trace hb]
    linarith only [mul_le_mul_of_nonneg_left hg hp.le]
  have h₂ := directional U W (-G) ha (mul_pos hp hk) (he hp hp'.le) hδ hD hB
    (robust_dom V hr hq (by linarith only [hp])) ht
    (by rw [transpose_neg, neg_mul_neg]; exact hu')
    (by rw [transpose_neg, neg_mul_neg]; exact hv)
  have h₃ := robust_trace hb (logOp W)
  rw [tangent W] at h₃
  rw [h₃]
  calc
    _ = p * (((1-p)*κ)^2 / a * (log (1/δ)-1)) +
        (1-p) * ((p*κ)^2 / a * (log (1/δ)-1)) := by ring
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left h₁ hp.le, mul_le_mul_of_nonneg_left h₂ hq.le]

end LogRank.Photon
