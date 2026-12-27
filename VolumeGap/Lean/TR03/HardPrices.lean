module

public import TR03.HardRead
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Separate costs of the head and the clipped complement. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Hard
open Matrix Finset
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {l : ι → ℝ} {a b : ℝ} {H : Finset ι}

def prices (l : ι → ℝ) (H : Finset ι) (b : ℝ) (i : ↥Hᶜ) :=
  min 1 (l i.val / b)

theorem price_weight (hl : Positive l) (H : Finset ι) (hb : 0 < b) :
    Weight (diagonal (prices l H b)) := by
  have he : ∀ i, 0 ≤ prices l H b i := fun i => le_min zero_le_one (div_nonneg (hl _).le hb.le)
  refine ⟨PosSemidef.diagonal he,?_,diagonal (fun i => Real.sqrt (prices l H b i)),
    diagonal_transpose _,?_⟩
  · have hc := PosSemidef.diagonal (d := fun i => 1 - prices l H b i)
      (fun i => sub_nonneg.mpr (show prices l H b i ≤ 1 from min_le_left _ _))
    rw [← diagonal_one]
    simpa only [diagonal_sub] using hc
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  exact (Real.mul_self_sqrt (he i)).symm

omit [DecidableEq κ] in
theorem read_head (hl : Positive l) (ha : ∀ i ∈ H, a ≤ l i)
    (G : Matrix ι κ ℝ) (B : Matrix κ H ℝ) :
    a * ((1-rows G H*B)ᵀ * (1-rows G H*B)).trace ≤
      noise (diagonal l) (inc H - G * B) := by
  have ht := rows_bound hl (inc H - G * B) H (fun _ => a) (fun i => ha _ i.property)
  have hd : diagonal (fun _ : ↥H => a) = a • (1 : Sq H) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [rows,Matrix.mul_sub,inc_isometry,← Matrix.mul_assoc,hd,noise,Matrix.mul_smul,
    Matrix.mul_one,Matrix.smul_mul,trace_smul,smul_eq_mul] at ht
  exact ht

omit [DecidableEq κ] in
theorem read_tail (hl : Positive l) (hb : 0 < b) (G : Matrix ι κ ℝ) (B : Matrix κ H ℝ) :
    b * noise (diagonal (prices l H b)) (rows G Hᶜ * B) ≤
      noise (diagonal l) (inc H - G * B) := by
  let d := prices l H b
  have ht := rows_bound hl (inc H - G * B) Hᶜ (fun i => b * d i) (fun i => by
    dsimp only [d,prices]
    rw [mul_comm]
    exact (le_div_iff₀ hb).mp (min_le_right _ _))
  have hd : diagonal (fun i => b * d i) = b • diagonal d := by
    ext i j
    by_cases h : i = j <;> simp [h]
  have hz : (inc Hᶜ)ᵀ * inc H = 0 := by
    have he := congrArg Matrix.transpose (inc_orth H)
    rwa [transpose_mul,transpose_transpose,transpose_zero] at he
  rw [rows,Matrix.mul_sub,hz,zero_sub,← Matrix.mul_assoc,hd,noise,transpose_neg,
    Matrix.neg_mul,Matrix.neg_mul,Matrix.mul_neg,neg_neg,Matrix.mul_smul,Matrix.smul_mul,
    trace_smul,smul_eq_mul] at ht
  exact ht


omit [DecidableEq κ] in
theorem read_poor (hl : Positive l) (ha : 0 < a) (hb : 0 < b)
    (hH : ∀ i ∈ H, a ≤ l i) (hcost : (Fintype.card κ:ℝ)*b ≤ a/4)
    (I : Finset ι) (V : Ortho ι) (herr : err (gram l V) I < (Fintype.card κ:ℝ)*b)
    (G : Matrix ι κ ℝ) (T : Matrix κ I ℝ) (hg : G * T = V.val * inc I) :
    poor (diagonal (prices l H b)) (rows G H) (rows G Hᶜ) := by
  obtain ⟨B,hB⟩ := read hl V I H G T hg
  have hh := hB.trans_lt herr
  refine ⟨B,?_,?_⟩
  · have hu := (read_head hl hH G B).trans_lt (hh.trans_le hcost)
    apply lt_of_mul_lt_mul_left _ ha.le
    rw [show a * (1/4:ℝ) = a/4 by ring]
    exact hu
  · have hu := (read_tail hl hb G B).trans_lt hh
    rw [mul_comm (Fintype.card κ:ℝ)] at hu
    exact lt_of_mul_lt_mul_left hu hb.le

end TR03.Hard
