module

public import LogRank.PhotonFilterDPI

/-! Compare the entropy gain of a binary mixture before and after a filter
with equal success probabilities on the two components. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Photon

open Matrix Real StatePick
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J]
variable {A B D : Matrix I I ℝ} {E G K : Matrix J J ℝ}
variable {F : Matrix J J ℝ → ℝ → Matrix I I ℝ} {p : ℝ}

private theorem blend_trace (hb : B = p • A + (1-p) • D) (H : Matrix I I ℝ) :
    (B * H).trace = p * (A * H).trace + (1-p) * (D * H).trace := by
  rw [hb, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, trace_add,
    trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]

private theorem blend_mass (hk : G = p • E + (1-p) • K) (h : K.trace = E.trace) :
    G.trace = E.trace := by
  rw [hk, trace_add, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, h]
  ring

theorem Observation.mix (f : Observation F A E) (g : Observation F D K)
    (hb : B = p • A + (1-p) • D) (hk : G = p • E + (1-p) • K)
    (h : K.trace = E.trace) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    Observation F B G := by
  have h₀ := sub_nonneg.mpr hp'
  have hs := blend_mass hk h
  constructor
  · intro H a
    rw [blend_trace hb, blend_trace hk, f.first, g.first, h, hs]
    ring
  · intro H a
    rw [blend_trace hb, blend_trace hk, hs]
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (f.left H a) hp)
      (mul_le_mul_of_nonneg_left (g.left H a) h₀))
    rw [h]
    exact le_of_eq (by ring)
  intro H a
  rw [blend_trace hb, blend_trace hk, hs]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (f.right H a) hp)
    (mul_le_mul_of_nonneg_left (g.right H a) h₀))
  rw [h]
  exact le_of_eq (by ring)

private theorem dominates (U : View D) (hb : B = p • A + (1-p) • D)
    (hp : 0 < p) (hp' : p ≤ 1) : ∃ c : ℝ, (c • B - A).PosSemidef := by
  have hd : D.PosSemidef := by rw [U.eq]; exact Angle.build_pos U.O U.nn
  refine ⟨p⁻¹, ?_⟩
  rw [hb, smul_add, smul_smul, inv_mul_cancel₀ hp.ne', one_smul, add_sub_cancel_left]
  exact (hd.smul (sub_nonneg.mpr hp')).smul (inv_nonneg.mpr hp.le)

theorem Observation.gain (f : Observation F A E) (g : Observation F D K)
    (V : View A) (U : View D) (W : View B) (V' : View E) (U' : View K) (W' : View G)
    (ha : A.trace = 1) (hd : D.trace = 1) (he : E.trace ≤ 1) (h : K.trace = E.trace)
    (hb : B = p • A + (1-p) • D) (hk : G = p • E + (1-p) • K)
    (hp : 0 < p) (hp' : p < 1) :
    p * V'.val + (1-p) * U'.val - W'.val ≤
      p * V.val + (1-p) * U.val - W.val := by
  have hf := f.mix g hb hk h hp.le hp'.le
  have hs := blend_mass hk h
  have h₁ := f.dpi hf V W V' W' ha he hs
    (dominates U hb hp hp'.le) (dominates U' hk hp hp'.le)
  have hb' : B = (1-p) • D + (1-(1-p)) • A := by rw [sub_sub_cancel, add_comm, ← hb]
  have hk' : G = (1-p) • K + (1-(1-p)) • E := by rw [sub_sub_cancel, add_comm, ← hk]
  have h₂ := g.dpi hf U W U' W' hd (h.trans_le he) (hs.trans h.symm)
    (dominates V hb' (by linarith) (by linarith)) (dominates V' hk' (by linarith) (by linarith))
  have h₃ := blend_trace hb (logOp W)
  have h₄ := blend_trace hk (logOp W')
  rw [tangent W] at h₃
  rw [tangent W'] at h₄
  linarith only [mul_le_mul_of_nonneg_left h₁ hp.le,
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hp'.le), h₃, h₄]

end LogRank.Photon
