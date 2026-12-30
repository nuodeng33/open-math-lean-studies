module

public import LogRank.PhotonFlexTest
public import LogRank.PhotonScalar

/-! A one-sided relative entropy charge retaining the contribution of
the common failure outcome, including singular endpoints. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Photon

open Matrix Real StatePick
open scoped Classical

variable {I : Type} [Fintype I] {A B D P Q : Matrix I I ℝ} {p : ℝ}

private def pair (a b : ℝ) (i : Bool) := if i then a else b

private theorem recognized_log (p a : ℝ) :
    a * log (a/(p*a)) = a * log (1/p) := by
  by_cases ha : a = 0
  · rw [ha, zero_mul, zero_mul]
  rw [show a/(p*a) = 1/p by
    simpa only [one_mul] using mul_div_mul_right (1:ℝ) p ha]

theorem flex_relative (V : View A) (W : View B)
    (ha : A.PosSemidef) (hd : D.PosSemidef) (ha₁ : A.trace = 1) (hd₁ : D.trace = 1)
    (hb : B = p • A + (1-p) • D) (hp : 0 < p) (hp' : p ≤ 1)
    (hps : Pᵀ = P) (hpi : P * P = P) (hqs : Qᵀ = Q) (hqi : Q * Q = Q)
    (hdp : D*P = 0) (haq : A*Q = 0) :
    let a := (A*P).trace
    let d := (D*Q).trace
    let c := p*(1-a) + (1-p)*(1-d)
    a * log (1/p) + (1-a) * log ((1-a)/c) ≤ V.val - (A * logOp W).trace := by
  intro a d c
  have hab : ∃ k : ℝ, (k • B - A).PosSemidef := by
    refine ⟨p⁻¹, ?_⟩
    rw [hb, smul_add, smul_smul, inv_mul_cancel₀ hp.ne', one_smul, add_sub_cancel_left]
    exact (hd.smul (sub_nonneg.mpr hp')).smul (inv_nonneg.mpr hp.le)
  obtain ⟨ha₀, ha'⟩ : 0 ≤ a ∧ a ≤ 1 := trace_probability ha ha₁ P hps hpi
  have hd' : d ≤ 1 := (trace_probability hd hd₁ Q hqs hqi).2
  have hz : 0 ≤ (1-p)*(1-d) := mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hd')
  have h₁ (i : Bool) : 0 ≤ pair a (1-a) i := by
    cases i
    · exact sub_nonneg.mpr ha'
    exact ha₀
  have h₂ (i : Bool) : 0 ≤ pair (p*a) c i := by
    cases i
    · exact add_nonneg (mul_nonneg hp.le (sub_nonneg.mpr ha')) hz
    exact mul_nonneg hp.le ha₀
  have h₃ : ∑ i, pair a (1-a) i = 1 := by
    rw [Fintype.sum_bool]
    exact add_sub_cancel _ _
  have h₄ (i : Bool) : 0 < pair a (1-a) i → 0 < pair (p*a) c i := by
    cases i
    · exact fun h => add_pos_of_pos_of_nonneg (mul_pos hp h) hz
    exact mul_pos hp
  have h := scalar (lhs V W) (rhs V W) (pair a (1-a)) (pair (p*a) c)
    (lhs_nn V W) (rhs_nn V W) h₁ h₂ ((sum_lhs V W).trans ha₁) h₃ (support V W hab) h₄
    (fun t ht => by
      obtain ⟨H, hH⟩ := flex_test (Angle.sym ha) (Angle.sym hd) ha₁ hd₁ hb
        hps hpi hqs hqi hdp haq t
      rw [Fintype.sum_bool]
      exact hH.trans_le (variational V W H t ht))
  rw [Fintype.sum_bool, cross_log V W hab] at h
  rw [← recognized_log]
  exact h

end LogRank.Photon
