module

public import LogRank.FoldKernelWords

/-! Renaming preserves both Sobolev weights, including the empty word. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fold

open Matrix Jet Compression Square Square.Fast
open scoped Classical

variable {Z V : Type} [Fintype Z] [Fintype V] {d : ℕ}

private theorem diagonal_inject (d : ℕ) (e : Z ↪ V) (w : ℕ → ℝ) :
    diagonal (fun a : Key V d => w a.val.length) * inject d e =
      inject d e * diagonal (fun a : Key Z d => w a.val.length) := by
  ext a b
  rw [diagonal_mul,mul_diagonal,inject,of_apply]
  by_cases h : a = along d e b
  · simp only [h,along_length,↓reduceIte,mul_one,one_mul]
  simp only [h,↓reduceIte,mul_zero,zero_mul]

theorem up_inject (d : ℕ) (e : Z ↪ V) :
    Sobolev.up V d * inject d e = inject d e * Sobolev.up Z d :=
  diagonal_inject d e (fun n => (Sobolev.w n)⁻¹)

theorem down_inject (d : ℕ) (e : Z ↪ V) :
    Sobolev.down V d * inject d e = inject d e * Sobolev.down Z d :=
  diagonal_inject d e Sobolev.w

theorem up_pull (d : ℕ) (e : Z ↪ V) :
    (inject d e)ᵀ * Sobolev.up V d = Sobolev.up Z d * (inject d e)ᵀ := by
  simpa only [transpose_mul,Sobolev.up_symm] using congrArg Matrix.transpose (up_inject d e)

theorem down_pull (d : ℕ) (e : Z ↪ V) :
    (inject d e)ᵀ * Sobolev.down V d = Sobolev.down Z d * (inject d e)ᵀ := by
  simpa only [transpose_mul,Sobolev.down_symm] using congrArg Matrix.transpose (down_inject d e)

theorem kernel_inject (e : Z ↪ V) (v : Key Z d → ℝ) :
    Sobolev.kernel (inject d e *ᵥ v) =
      inject d e * Sobolev.kernel v * (inject d e)ᵀ := by
  unfold Sobolev.kernel
  rw [hankel_inject,← Matrix.mul_assoc,← Matrix.mul_assoc,up_inject,
    Matrix.mul_assoc _ _ (Sobolev.up V d),up_pull]
  simp only [Matrix.mul_assoc]

theorem kernel_pull (e : Z ↪ V) (v : Key V d → ℝ) :
    Sobolev.kernel ((inject d e)ᵀ *ᵥ v) =
      (inject d e)ᵀ * Sobolev.kernel v * inject d e := by
  unfold Sobolev.kernel
  rw [hankel_pull,← Matrix.mul_assoc,← Matrix.mul_assoc,← up_pull,
    Matrix.mul_assoc _ _ (Sobolev.up Z d),← up_inject]
  simp only [Matrix.mul_assoc]

theorem hankel_inject_diff (e : Z ↪ V) (v : Key V d → ℝ) (w : Key Z d → ℝ) :
    Angle.mass (hankel v - inject d e * hankel w * (inject d e)ᵀ) ≤
      ((d:ℝ)+1)*en (v - inject d e *ᵥ w) := by
  rw [← hankel_inject]
  exact hankel_diff_mass _ _

theorem kernel_inject_diff (e : Z ↪ V) (v : Key V d → ℝ) (w : Key Z d → ℝ) :
    Angle.mass (Sobolev.kernel v - inject d e * Sobolev.kernel w * (inject d e)ᵀ) ≤
      ((16:ℝ)^d)^2 * (((d:ℝ)+1)*en (v - inject d e *ᵥ w)) := by
  rw [← kernel_inject]
  exact kernel_diff_mass _ _

end LogRank.Fold
