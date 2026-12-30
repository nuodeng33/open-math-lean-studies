module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Ring

/-! The two-outcome variational test and the support of each outcome. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Photon

open Matrix
open scoped Classical

variable {I : Type} [Fintype I] {A B : Matrix I I ℝ}

private theorem complement (P : Matrix I I ℝ) (hs : Pᵀ = P) (hi : P * P = P) :
    (1 - P)ᵀ = 1 - P ∧ (1 - P) * (1 - P) = 1 - P := by
  constructor
  · rw [transpose_sub,transpose_one,hs]
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hi,sub_self,sub_zero]

private theorem projected_nonneg (ha : A.PosSemidef)
    (P : Matrix I I ℝ) (hs : Pᵀ = P) (hi : P * P = P) : 0 ≤ (A * P).trace := by
  have h := (ha.conjTranspose_mul_mul_same P).trace_nonneg
  rw [conjTranspose_eq_transpose_of_trivial,hs,Matrix.mul_assoc,trace_mul_comm,
      Matrix.mul_assoc,hi] at h
  exact h

theorem trace_bounds (ha : A.PosSemidef) (P : Matrix I I ℝ) (hs : Pᵀ = P)
    (hi : P * P = P) : 0 ≤ (A * P).trace ∧ (A * P).trace ≤ A.trace := by
  obtain ⟨hs',hi'⟩ := complement P hs hi
  have h := projected_nonneg ha (1 - P) hs' hi'
  rw [Matrix.mul_sub,Matrix.mul_one,trace_sub] at h
  exact ⟨projected_nonneg ha P hs hi,sub_nonneg.mp h⟩

theorem trace_probability (ha : A.PosSemidef) (hta : A.trace = 1)
    (P : Matrix I I ℝ) (hs : Pᵀ = P) (hi : P * P = P) :
    0 ≤ (A * P).trace ∧ (A * P).trace ≤ 1 := by
  simpa only [hta] using trace_bounds ha P hs hi

theorem trace_support (hb : B.PosSemidef) (h : ∃ c : ℝ, (c • B - A).PosSemidef)
    (P : Matrix I I ℝ) (hs : Pᵀ = P) (hi : P * P = P)
    (hp : 0 < (A * P).trace) : 0 < (B * P).trace := by
  obtain ⟨c,hc⟩ := h
  have hm := projected_nonneg hc P hs hi
  rw [Matrix.sub_mul,Matrix.smul_mul,trace_sub,trace_smul,smul_eq_mul] at hm
  exact (projected_nonneg hb P hs hi).lt_of_ne fun he => by
    rw [← he,mul_zero] at hm
    exact (not_lt_of_ge (sub_nonneg.mp hm)) hp

theorem complement_support (hb : B.PosSemidef) (hta : A.trace = 1) (htb : B.trace = 1)
    (h : ∃ c : ℝ, (c • B - A).PosSemidef) (P : Matrix I I ℝ)
    (hs : Pᵀ = P) (hi : P * P = P) :
    0 < 1 - (A * P).trace → 0 < 1 - (B * P).trace := by
  obtain ⟨hs',hi'⟩ := complement P hs hi
  simpa only [Matrix.mul_sub,Matrix.mul_one,trace_sub,hta,htb] using
    trace_support hb h (1 - P) hs' hi'

private def mix (P : Matrix I I ℝ) (a b : ℝ) : Matrix I I ℝ := a • P + b • (1 - P)

private theorem mix_square (P : Matrix I I ℝ) (hi : P * P = P) (a b : ℝ) :
    mix P a b * mix P a b = mix P (a^2) (b^2) := by
  have h₁ : P * (1 - P) = 0 := by rw [Matrix.mul_sub,Matrix.mul_one,hi,sub_self]
  have h₂ : (1 - P) * P = 0 := by rw [Matrix.sub_mul,Matrix.one_mul,hi,sub_self]
  have h₃ : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul,Matrix.one_mul,h₁,sub_zero]
  simp only [mix,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    hi,h₁,h₂,h₃,smul_zero,zero_add,add_zero,smul_smul,sq]

private theorem mix_trace (ha : A.trace = 1) (P : Matrix I I ℝ) (a b : ℝ) :
    (A * mix P a b).trace = a * (A * P).trace + b * (1 - (A * P).trace) := by
  rw [mix,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_one,
    trace_add,trace_smul,trace_smul,trace_sub,ha,smul_eq_mul,smul_eq_mul]

private theorem optimum {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : 0 < t) :
    let a := p / (q + t*p)
    2*(a*p) - a^2*q - t*(a^2*p) = p^2 / (q + t*p) := by
  rcases hp.eq_or_lt with he|he
  · simp [← he]
  let a := p / (q + t*p)
  have h : (q + t*p)*a = p := mul_div_cancel₀ _ (add_pos_of_nonneg_of_pos hq (mul_pos ht he)).ne'
  calc
    2*(a*p) - a^2*q - t*(a^2*p) = p*a + (p - (q + t*p)*a)*a := by ring
    _ = p^2 / (q + t*p) := by rw [h,sub_self,zero_mul,add_zero,sq,mul_div_assoc]

/-- The classical resolvent of the two outcomes is attained by a matrix
test constant on the range and the kernel of the projection. -/
theorem project_test (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hta : A.trace = 1) (htb : B.trace = 1) (P : Matrix I I ℝ)
    (hs : Pᵀ = P) (hi : P * P = P) (t : ℝ) (ht : 0 < t) :
    let p := (A * P).trace
    let q := (B * P).trace
    ∃ H : Matrix I I ℝ, p^2 / (q + t*p) + (1-p)^2 / (1-q + t*(1-p)) =
      2*(A*H).trace - (B*(Hᵀ*H)).trace - t*(A*(H*Hᵀ)).trace := by
  obtain ⟨hp,hp'⟩ := trace_probability ha hta P hs hi
  obtain ⟨hq,hq'⟩ := trace_probability hb htb P hs hi
  intro p q
  let a := p / (q + t*p)
  let b := (1-p) / (1-q + t*(1-p))
  have hm : (mix P a b)ᵀ = mix P a b := by
    rw [mix,transpose_add,transpose_smul,transpose_smul,transpose_sub,transpose_one,hs]
  refine ⟨mix P a b,?_⟩
  rw [hm,mix_square P hi,mix_trace hta,mix_trace htb,mix_trace hta]
  have hx : 2*(a*p) - a^2*q - t*(a^2*p) = p^2 / (q + t*p) := optimum hp hq ht
  have hy : 2*(b*(1-p)) - b^2*(1-q) - t*(b^2*(1-p)) =
      (1-p)^2 / (1-q + t*(1-p)) := optimum (sub_nonneg.mpr hp') (sub_nonneg.mpr hq') ht
  rw [← hx,← hy]
  dsimp only [p,q]
  ring

end LogRank.Photon
