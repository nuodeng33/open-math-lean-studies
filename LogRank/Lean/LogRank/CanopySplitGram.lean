module

public import LogRank.HalveFlowSpectral
public import LogRank.ProjectionTrace
public import LogRank.JetRankShapes

/-! Spectral coordinates of the right Gram matrix and its filtered tests. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.CanopySplit

open Finset Matrix Real Angle Moment
open scoped Classical

open BinaryGrowth StatePick HalveFlow

variable {L I : Type} [Fintype L] [Fintype I] {T : Matrix I L ℝ}

def band (W : View (Tᵀ * T)) (f : L → ℝ) : Matrix L L ℝ :=
  rebuild W.O f

theorem band_symm (W : View (Tᵀ * T)) (f : L → ℝ) :
    (band W f)ᵀ = band W f := by
  simp only [band,rebuild,transpose_mul,transpose_transpose,diagonal_transpose,Matrix.mul_assoc]

theorem band_square (W : View (Tᵀ * T)) (f : L → ℝ)
    (hf : ∀ i, f i * f i = f i) : band W f * band W f = band W f := by
  simp only [band,build_prod W.right,hf]

theorem band_test (W : View (Tᵀ * T)) (f v : L → ℝ) :
    test (band W f) v = ∑ i, ((W.Oᵀ *ᵥ v) i)^2 * (f i)^2 := by
  rw [test_cov,band_symm,band,build_prod W.right,coord_ray]
  simp only [sq]

theorem band_mass (W : View (Tᵀ * T)) (f : L → ℝ) :
    mass (band W f) = ∑ i, (f i)^2 := by
  rw [mass,band_symm,band,build_prod W.right,rebuild,trace_mul_comm,
    ← Matrix.mul_assoc,W.right,Matrix.one_mul,trace_diagonal]
  simp only [sq]

theorem band_short (W : View (Tᵀ * T)) (f : L → ℝ) (hf : ∀ i, (f i)^2 ≤ 1) :
    Contractive (band W f) := by
  intro v
  rw [band_test,← coord_norm W v]
  exact sum_le_sum fun i _ => mul_le_of_le_one_right (sq_nonneg _) (hf i)

theorem band_gram (W : View (Tᵀ * T)) (f v : L → ℝ) :
    test T (band W f *ᵥ v) = ∑ i, ((W.Oᵀ *ᵥ v) i)^2 * (W.d i * (f i)^2) := by
  have he : test T (band W f *ᵥ v) = test (T * band W f) v := by
    rw [test,test,mulVec_mulVec]
  rw [he,test_cov,transpose_mul,band_symm,Matrix.mul_assoc,← Matrix.mul_assoc Tᵀ]
  conv => lhs; arg 2; arg 1; arg 2; arg 1; rw [W.eq]
  rw [band,build_prod W.right,build_prod W.right,coord_ray]
  exact sum_congr rfl fun _ _ => by ring

theorem band_sum (W : View (Tᵀ * T)) (f g h : L → ℝ)
    (hu : ∀ i, f i + (g i + h i) = 1) :
    band W f + (band W g + band W h) = 1 := by
  simp only [band,rebuild,← Matrix.add_mul,← Matrix.mul_add]
  have he : diagonal f + (diagonal g + diagonal h) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [hu]
    simp [hij]
  rw [he,Matrix.mul_one,W.left]

theorem eig_sum (W : View (Tᵀ * T)) : ∑ i, W.d i = mass T := by
  rw [W.sum_d,mass,trace_mul_comm]

end LogRank.CanopySplit
