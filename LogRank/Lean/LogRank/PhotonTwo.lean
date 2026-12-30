module

public import LogRank.PhotonTwoTest
public import LogRank.PhotonScalar

/-! A common lower bound on the recognition probabilities charges the full
logarithm of the inverse prior. Orthogonality between the two tests is unnecessary. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Photon

open Matrix Real StatePick
open scoped Classical
variable {I : Type} [Fintype I] {A B D P Q : Matrix I I ℝ} {p q : ℝ}

private def outcome (q : ℝ) (i : Bool) : ℝ := if i then q else 1-q

private def reference (p q : ℝ) (i : Bool) : ℝ := if i then p*q else 1-q

private theorem outcome_log (p q : ℝ) :
    (∑ i, outcome q i * log (outcome q i / reference p q i)) = q * log (1/p) := by
  rw [Fintype.sum_bool]
  change q * log (q / (p*q)) + (1-q) * log ((1-q)/(1-q)) = q * log (1/p)
  have h (z : ℝ) : z * log (z/z) = 0 := by
    by_cases hz : z = 0
    · rw [hz, zero_mul]
    rw [div_self hz, log_one, mul_zero]
  rw [h, add_zero]
  by_cases hq : q = 0
  · rw [hq, zero_mul, zero_mul]
  rw [show q / (p*q) = 1/p by
    simpa only [one_mul] using mul_div_mul_right (1:ℝ) p hq]

theorem two_form (V : View A) (W : View B)
    (hd : D.PosSemidef) (ha₁ : A.trace = 1) (hd₁ : D.trace = 1)
    (hb : B = p • A + (1-p) • D) (hp : 0 < p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hps : Pᵀ = P) (hqs : Qᵀ = Q)
    (hap : q ≤ 2*(A*P).trace - (A*(P*P)).trace)
    (hdq : q ≤ 2*(D*Q).trace - (D*(Q*Q)).trace)
    (hdp : D*P = 0) (haq : A*Q = 0) :
    q * log (1/p) ≤ V.val - (A * logOp W).trace := by
  have hab : ∃ c : ℝ, (c • B - A).PosSemidef := by
    refine ⟨p⁻¹, ?_⟩
    rw [hb, smul_add, smul_smul, inv_mul_cancel₀ hp.ne', one_smul, add_sub_cancel_left]
    exact (hd.smul (sub_nonneg.mpr hp')).smul (inv_nonneg.mpr hp.le)
  have hA : Aᵀ = A := by
    rw [← V.rt_sq, transpose_mul, V.rt_symm]
  have h₁ (i : Bool) : 0 ≤ outcome q i := by
    cases i
    · exact sub_nonneg.mpr hq'
    exact hq
  have h₂ (i : Bool) : 0 ≤ reference p q i := by
    cases i
    · exact sub_nonneg.mpr hq'
    exact mul_nonneg hp.le hq
  have h₃ : ∑ i, outcome q i = 1 := by
    rw [Fintype.sum_bool]
    change q + (1-q) = 1
    rw [add_comm, sub_add_cancel]
  have h₄ (i : Bool) : 0 < outcome q i → 0 < reference p q i := by
    cases i
    · exact fun h => h
    exact mul_pos hp
  rw [← outcome_log, ← cross_log V W hab]
  refine scalar (lhs V W) (rhs V W) (outcome q) (reference p q)
    (lhs_nn V W) (rhs_nn V W) h₁ h₂ ((sum_lhs V W).trans ha₁) h₃ (support V W hab) h₄ ?_
  intro t ht
  obtain ⟨H,hH⟩ := two_test hA (Angle.sym hd) ha₁ hd₁ hb hp hp' hps hqs hap hdq hdp haq t ht
  rw [Fintype.sum_bool]
  exact hH.trans (variational V W H t ht)

theorem two (V : View A) (W : View B)
    (hd : D.PosSemidef) (ha₁ : A.trace = 1) (hd₁ : D.trace = 1)
    (hb : B = p • A + (1-p) • D) (hp : 0 < p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hps : Pᵀ = P) (hpi : P * P = P) (hqs : Qᵀ = Q) (hqi : Q * Q = Q)
    (hap : q ≤ (A*P).trace) (hdq : q ≤ (D*Q).trace) (hdp : D*P = 0) (haq : A*Q = 0) :
    q * log (1/p) ≤ V.val - (A * logOp W).trace := by
  apply two_form V W hd ha₁ hd₁ hb hp hp' hq hq' hps hqs _ _ hdp haq
  · rw [hpi]
    linarith only [hap]
  rw [hqi]
  linarith only [hdq]

end LogRank.Photon
