module

public import LogRank.LensLeft
public import LogRank.FrostSupport

/-! Normalize the action on the prescribed left vector, with no singular vector choice. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Aim

open Finset Real Matrix Jet Moment
open scoped Classical
variable {d e r t : ℕ}

variable {H L I Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ}

def level (M : Matrix H L ℝ) (v : H → ℝ) : ℝ :=
  √(test Mᵀ v)

def Good (M : Matrix H L ℝ) (v : H → ℝ) (τ : ℝ) : Prop :=
  level M v ≤ τ ∨ ¬ opLE M (2 * level M v)

def small (U : Finset Y) (A : Y → Matrix H I ℝ) (v : Y → H → ℝ)
    (S : Matrix L I ℝ) (τ : ℝ) :=
  U.filter fun i => Good (A i * Sᵀ) (v i) τ

theorem mem_small {U : Finset Y} {A : Y → Matrix H I ℝ} {v : Y → H → ℝ}
    {S : Matrix L I ℝ} {τ : ℝ} {i : Y} :
    i ∈ small U A v S τ ↔ i ∈ U ∧ Good (A i * Sᵀ) (v i) τ :=
  mem_filter

theorem normalize {M : Matrix H L ℝ} {v : H → ℝ} {b : Z → ℝ}
    (ht : 0 < t) (h : ¬ Good M v ((t^d:ℕ):ℝ)⁻¹)
    (hb : b ⬝ᵥ b ≤ 1) (hf : flat M = Qᵀ *ᵥ b) :
    ∃ (w : L → ℝ) (B : Matrix H L ℝ) (c : Z → ℝ),
      w ⬝ᵥ w = 1 ∧ Bᵀ *ᵥ v = w ∧ opLE B 2 ∧
      c ⬝ᵥ c ≤ ((t^d:ℕ):ℝ)^2 ∧ flat B = Qᵀ *ᵥ c := by
  unfold Good at h
  push Not at h
  let a := level M v
  have ha : 0 < a := lt_trans (by positivity) h.1
  have hx : test Mᵀ v = a^2 := (sq_sqrt (test_nonneg Mᵀ v)).symm
  refine ⟨a⁻¹ • (Mᵀ *ᵥ v), a⁻¹ • M, a⁻¹ • b, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← smul_mulVec]
    change test _ _ = _
    rw [test_scale, hx, inv_pow, inv_mul_cancel₀ (by positivity)]
  · rw [transpose_smul, smul_mulVec]
  · intro x
    rw [test_scale]
    calc
      _ ≤ (a⁻¹)^2 * ((2*a)^2 * (x ⬝ᵥ x)) :=
        mul_le_mul_of_nonneg_left (h.2 x) (sq_nonneg _)
      _ = _ := by field_simp
  · have hh : a⁻¹ ≤ ((t^d:ℕ):ℝ) :=
      (inv_le_inv₀ ha (by positivity)).mpr h.1.le |>.trans_eq (inv_inv _)
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq]
    exact (mul_le_of_le_one_right (sq_nonneg _) hb).trans
      (pow_le_pow_left₀ (by positivity) hh _)
  rw [mulVec_smul, ← hf]
  rfl

end LogRank.Aim
