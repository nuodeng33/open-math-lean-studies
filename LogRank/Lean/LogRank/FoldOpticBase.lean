module

public import LogRank.FoldGuide
public import LogRank.FoldKernelResidual
public import LogRank.DoubleMarkScale
public import LogRank.JetAdvCost

/-! Normalization and scale transport on a rectangular kernel. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fold

open Finset Real Matrix Jet Compression Grade Square Square.Fast
open Square.Fast.DoubleMark (boost boost_mass)
open scoped Classical

variable {Z V I J : Type} [Fintype Z] [Fintype V] {h d n : ℕ}

def opticScale (h : ℕ) : ℝ := 4^h * √((h:ℝ)+1)

theorem opticScale_pos (h : ℕ) : 0 < opticScale h := by
  unfold opticScale
  positivity

theorem opticScale_sq (h : ℕ) :
    (opticScale h)^2 = ((4:ℝ)^h)^2 * ((h:ℝ)+1) := by
  rw [opticScale,mul_pow,Real.sq_sqrt (by positivity)]

theorem boost_sub (c : ℝ) (A B : Matrix (Key Z d) I ℝ) :
    boost c (A-B) = boost c A - boost c B := by
  rw [boost,Matrix.mul_sub,smul_sub]
  rfl

theorem boost_mul [Fintype I] (c : ℝ) (A : Matrix (Key Z d) I ℝ) (B : Matrix I J ℝ) :
    boost c (A * B) = boost c A * B := by
  rw [boost,boost,Matrix.smul_mul,Matrix.mul_assoc]

theorem boost_inject (c : ℝ) (e : Z ↪ V) (A : Matrix (Key Z d) (Key Z h) ℝ) :
    boost c (inject d e * A * (inject h e)ᵀ) =
      inject d e * boost c A * (inject h e)ᵀ := by
  rw [boost,boost,Matrix.mul_smul,Matrix.smul_mul,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,← inject_damp,Matrix.mul_assoc (inject d e)]

theorem pad_empty (p : h ≤ d) (A : Matrix (Key Z h) I ℝ) (i : I) :
    (keyPad Z p * A) (empty Z d) i = A (empty Z h) i := by
  rw [Matrix.mul_apply,sum_eq_single_of_mem (empty Z h) (mem_univ _)]
  · have he : empty Z d = embed Z p (empty Z h) := rfl
    simp [keyPad,he]
  intro b _ hb
  have hx : empty Z d ≠ embed Z p b :=
    fun he => hb ((embed Z p).injective (he.symm.trans (show empty Z d = embed Z p (empty Z h) from rfl)))
  simp [keyPad,hx]

theorem paddedCap_empty (p : h ≤ d) (hd : h ≤ n) (w : Z → ℕ)
    (W : ℕ) (r : Z → ℝ) (v : Key Z n → ℝ) (i : Key Z h) :
    paddedCap p hd w W r v (empty Z d) i = 0 := by
  unfold paddedCap cap
  rw [Matrix.mul_assoc,down_kernel,pad_empty]
  simp [Matrix.mul_apply,hankel_empty]

theorem paddedCap_sub (p : h ≤ d) (hd : h ≤ n) (w : Z → ℕ)
    (W : ℕ) (r : Z → ℝ) (v y : Key Z n → ℝ) :
    paddedCap p hd w W r (v-y) = paddedCap p hd w W r v - paddedCap p hd w W r y := by
  unfold paddedCap
  rw [cap_sub,Matrix.mul_sub]

end LogRank.Fold
