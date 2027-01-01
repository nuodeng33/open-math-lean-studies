module

public import LogRank.Aim
public import LogRank.SlalomBoost

/-! Normalize a prescribed response for the amplified one-sided test. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.GlideAim

open Finset Real Matrix Jet Moment
open scoped Classical
variable {d E r t u k : ℕ}

variable {H L I Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ}

open Aim (level)

/-- The left tensor power only enters the base inequality through the width. -/
structure Room (d E u t k : ℕ) : Prop where
  base : MatchScale.Room d 0 u
  precision : t = u^(8*d)
  powers : Slalom.width d (E*(k+1)) ^ Slalom.depth d (E+E) ≤ t

theorem base_room (h : Room d E u t k) : MatchScale.Room d 0 t :=
  Frost.raise_base h.base ((Frost.power_ge h.base).trans_eq h.precision.symm)

theorem Room.pos (h : Room d E u t k) : 0 < t := (base_room h).pos

def gain (k : ℕ) : ℝ := √(3*(k:ℝ)+4)

theorem gain_pos (k : ℕ) : 0 < gain k := by
  unfold gain
  positivity

def response (M : Matrix H L ℝ) (v : H → ℝ) : L → ℝ :=
  (level M v)⁻¹ • (Mᵀ *ᵥ v)

def Good (M : Matrix H L ℝ) (v : H → ℝ) (τ : ℝ) (k : ℕ) : Prop :=
  level M v ≤ τ ∨ ¬ opLE M (gain k * level M v)

def small (U : Finset Y) (A : Y → Matrix H I ℝ) (v : Y → H → ℝ)
    (S : Matrix L I ℝ) (τ : ℝ) (k : ℕ) :=
  U.filter fun i => Good (A i * Sᵀ) (v i) τ k

theorem mem_small {U : Finset Y} {A : Y → Matrix H I ℝ} {v : Y → H → ℝ}
    {S : Matrix L I ℝ} {τ : ℝ} {i : Y} :
    i ∈ small U A v S τ k ↔ i ∈ U ∧ Good (A i * Sᵀ) (v i) τ k :=
  mem_filter

theorem normalize {M : Matrix H L ℝ} {v : H → ℝ} {b : Z → ℝ}
    (ht : 0 < t) (h : ¬ Good M v ((t^d:ℕ):ℝ)⁻¹ k)
    (hb : b ⬝ᵥ b ≤ 1) (hf : flat M = Qᵀ *ᵥ b) :
    ∃ (B : Matrix H L ℝ) (c : Z → ℝ),
      response M v ⬝ᵥ response M v = 1 ∧ Bᵀ *ᵥ v = response M v ∧
      (∀ x, test B x ≤ (3*(k:ℝ)+4) * (x ⬝ᵥ x)) ∧
      c ⬝ᵥ c ≤ ((t^d:ℕ):ℝ)^2 ∧ flat B = Qᵀ *ᵥ c := by
  unfold Good at h
  push Not at h
  let a := level M v
  have ha : 0 < a := lt_trans (by positivity) h.1
  have hx : test Mᵀ v = a^2 := (sq_sqrt (test_nonneg Mᵀ v)).symm
  unfold response
  refine ⟨a⁻¹ • M, a⁻¹ • b, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← smul_mulVec]
    change test _ _ = _
    rw [test_scale, hx, inv_pow, inv_mul_cancel₀ (by positivity)]
  · rw [transpose_smul, smul_mulVec]
  · intro x
    rw [test_scale]
    calc
      _ ≤ (a⁻¹)^2 * ((gain k * a)^2 * (x ⬝ᵥ x)) :=
        mul_le_mul_of_nonneg_left (h.2 x) (sq_nonneg _)
      _ = _ := by
        rw [mul_pow, gain, sq_sqrt (by positivity : (0:ℝ) ≤ 3*(k:ℝ)+4)]
        field_simp
  · have hh : a⁻¹ ≤ ((t^d:ℕ):ℝ) :=
      (inv_le_inv₀ ha (by positivity)).mpr h.1.le |>.trans_eq (inv_inv _)
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq]
    exact (mul_le_of_le_one_right (sq_nonneg _) hb).trans
      (pow_le_pow_left₀ (by positivity) hh _)
  rw [mulVec_smul, ← hf]
  rfl

end LogRank.GlideAim
