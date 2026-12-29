module

public import LogRank.PhaseGramSeries

/-! A Gaussian on two real vector lists with an alternating complex phase. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PhaseGram

open Matrix
open scoped ComplexOrder

variable {X Y I : Type} [Fintype I]

def kernel (m n : ℝ) (a : X → I → ℝ) (b : Y → I → ℝ) :
    Matrix (X × Y) (X × Y) ℝ :=
  Matrix.of fun u v =>
    Real.exp (m * (a u.1 ⬝ᵥ a v.1 - 1) + n * (b u.2 ⬝ᵥ b v.2 - 1))

def phase (m n c : ℝ) (a : X → I → ℝ) (b : Y → I → ℝ) :
    Matrix (X × Y) (X × Y) ℂ :=
  Matrix.of fun u v =>
    (kernel m n a b u v : ℂ) *
      Complex.exp (↑(c * (a u.1 ⬝ᵥ b v.2 - a v.1 ⬝ᵥ b u.2)) * Complex.I)

def amplitudes (s t : ℝ) (a : X → I → ℝ) (b : Y → I → ℝ) :
    Matrix (X × Y) I ℂ :=
  Matrix.of fun u k => ↑(s * a u.1 k) - ↑(t * b u.2 k) * Complex.I

theorem amplitude_pair (s t p q r v : ℝ) :
    (↑(s * p) - ↑(t * q) * Complex.I) * star (↑(s * r) - ↑(t * v) * Complex.I) =
      ↑(s^2 * (p * r) + t^2 * (q * v)) +
        ↑(s * t * (p * v - r * q)) * Complex.I := by
  simp
  ring_nf
  rw [Complex.I_sq]
  ring

theorem amplitudes_mul (s t : ℝ) (a : X → I → ℝ) (b : Y → I → ℝ) (u v : X × Y) :
    (amplitudes s t a b * (amplitudes s t a b)ᴴ) u v =
      ↑(s^2 * (a u.1 ⬝ᵥ a v.1) + t^2 * (b u.2 ⬝ᵥ b v.2)) +
        ↑(s * t * (a u.1 ⬝ᵥ b v.2 - a v.1 ⬝ᵥ b u.2)) * Complex.I := by
  simp only [Matrix.mul_apply, conjTranspose_apply, amplitudes, Matrix.of_apply,
    amplitude_pair, dotProduct, mul_sub, Finset.mul_sum, Finset.sum_add_distrib,
    Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_sub]
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]

theorem phase_pos (s t : ℝ) (a : X → I → ℝ) (b : Y → I → ℝ) :
    (phase (s^2) (t^2) (s*t) a b).PosSemidef := by
  have hh := entryExp_pos (posSemidef_self_mul_conjTranspose (amplitudes s t a b))
  have hp := hh.smul (Real.exp_pos (-(s^2 + t^2))).le
  convert hp using 1
  ext u v
  simp only [phase, kernel, Matrix.of_apply, Matrix.smul_apply, Complex.real_smul,
    Complex.ofReal_exp, amplitudes_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_more (s t r : ℝ) (a : X → I → ℝ) (b : Y → I → ℝ) :
    (phase (s^2) (t^2 + r^2) (s*t) a b).PosSemidef := by
  have hp := (phase_pos s t a b).hadamard (phase_pos 0 r a b)
  convert hp using 1
  ext u v
  simp only [Matrix.hadamard_apply, phase, kernel, Matrix.of_apply, Complex.ofReal_exp,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_pos_of_le {m n c : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hc : c^2 ≤ m*n)
    (a : X → I → ℝ) (b : Y → I → ℝ) :
    (phase m n c a b).PosSemidef := by
  rcases hm.eq_or_lt with he | hp
  · have hz : c = 0 := by
      rw [← he, zero_mul] at hc
      nlinarith only [hc]
    rw [← he, hz]
    simpa [Real.sq_sqrt hn] using phase_pos 0 (Real.sqrt n) a b
  · let s := Real.sqrt m
    let t := c / s
    have hs : 0 < s := Real.sqrt_pos.2 hp
    have hs2 : s^2 = m := Real.sq_sqrt hm
    have hst : s*t = c := mul_div_cancel₀ c hs.ne'
    have ht : t^2 ≤ n := by
      rw [show t = c / s from rfl, div_pow, hs2, div_le_iff₀ hp, mul_comm n]
      exact hc
    have h := phase_more s t (Real.sqrt (n-t^2)) a b
    rw [Real.sq_sqrt (sub_nonneg.mpr ht), add_sub_cancel, hs2, hst] at h
    exact h

theorem kernel_pos [Fintype X] [Fintype Y] {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (a : X → I → ℝ) (b : Y → I → ℝ) :
    (kernel m n a b).PosSemidef := by
  apply real_pos_of_complex
  simpa [Matrix.map, phase] using
    phase_pos_of_le hm hn (by simpa using mul_nonneg hm hn : (0:ℝ)^2 ≤ m*n) a b

end LogRank.PhaseGram
