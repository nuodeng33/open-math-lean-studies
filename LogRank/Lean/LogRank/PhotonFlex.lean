module

public import LogRank.PhotonFlexRelative

/-! Charge each side by its own recognition probability. The remaining
failure terms have a nonnegative weighted sum. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Photon

open Matrix Real StatePick
open scoped Classical

variable {I : Type} [Fintype I] {A B D P Q : Matrix I I ℝ} {p : ℝ}

private theorem failure {u v : ℝ} (hp : 0 < p) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u - (p*u+v) ≤ u * log (u/(p*u+v)) := by
  rcases hu.eq_or_lt with he | he
  · rw [← he, zero_mul, mul_zero, zero_add, zero_sub]
    exact neg_nonpos.mpr hv
  have h := one_sub_inv_le_log_of_pos (div_pos he
    (add_pos_of_pos_of_nonneg (mul_pos hp he) hv))
  have ht := mul_le_mul_of_nonneg_left h he.le
  rwa [inv_div, mul_sub, mul_one, mul_div_cancel₀ _ he.ne'] at ht

private theorem branch (V : View A) (W : View B)
    (ha : A.PosSemidef) (hd : D.PosSemidef) (ha₁ : A.trace = 1) (hd₁ : D.trace = 1)
    (hb : B = p • A + (1-p) • D) (hp : 0 < p) (hp' : p ≤ 1)
    (hps : Pᵀ = P) (hpi : P * P = P) (hqs : Qᵀ = Q) (hqi : Q * Q = Q)
    (hdp : D*P = 0) (haq : A*Q = 0) :
    let a := (A*P).trace
    let d := (D*Q).trace
    a * log (1/p) + ((1-a) - (p*(1-a)+(1-p)*(1-d))) ≤
      V.val - (A * logOp W).trace := by
  apply le_trans _ (flex_relative V W ha hd ha₁ hd₁ hb hp hp' hps hpi hqs hqi hdp haq)
  exact add_le_add le_rfl (failure hp
    (sub_nonneg.mpr (trace_probability ha ha₁ P hps hpi).2)
    (mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr (trace_probability hd hd₁ Q hqs hqi).2)))

theorem flex (V : View A) (U : View D) (W : View B)
    (ha : A.PosSemidef) (hd : D.PosSemidef) (ha₁ : A.trace = 1) (hd₁ : D.trace = 1)
    (hb : B = p • A + (1-p) • D) (hp : 0 < p) (hp' : p < 1)
    (hps : Pᵀ = P) (hpi : P * P = P) (hqs : Qᵀ = Q) (hqi : Q * Q = Q)
    (hdp : D*P = 0) (haq : A*Q = 0) :
    p*((A*P).trace * log (1/p)) + (1-p)*((D*Q).trace * log (1/(1-p))) ≤
      p*V.val + (1-p)*U.val - W.val := by
  have hb' : B = (1-p) • D + (1-(1-p)) • A := by rw [sub_sub_cancel, add_comm, ← hb]
  have hl := branch V W ha hd ha₁ hd₁ hb hp hp'.le hps hpi hqs hqi hdp haq
  have hr := branch U W hd ha hd₁ ha₁ hb' (sub_pos.mpr hp')
    (sub_le_self _ hp.le) hqs hqi hps hpi haq hdp
  have hh : p*(A * logOp W).trace + (1-p)*(D * logOp W).trace = W.val := by
    calc
      _ = ((p • A + (1-p) • D) * logOp W).trace := by
        rw [Matrix.add_mul, trace_add, Matrix.smul_mul, Matrix.smul_mul,
          trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
      _ = W.val := by rw [← hb, tangent W]
  linarith only [hh, mul_le_mul_of_nonneg_left hl hp.le,
    mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hp'.le)]

end LogRank.Photon
