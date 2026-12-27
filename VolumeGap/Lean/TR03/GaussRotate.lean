module

public import TR03.GaussSplit
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic.Linarith

/-! Orthogonal invariance and independence of complementary rotated coordinates. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Gauss
open Matrix MeasureTheory ProbabilityTheory
variable {ι κ α β : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]

open WithLp

private abbrev Fr (ι κ : Type) := EuclideanSpace ℝ (ι × κ)

private def mat (x : Fr ι κ) : Matrix ι κ ℝ := pack x.ofLp
private def vec (A : Matrix ι κ ℝ) : Fr ι κ := toLp 2 (fun t => A t.1 t.2)

omit [Fintype ι] [Fintype κ] in
private theorem mat_vec (A : Matrix ι κ ℝ) : mat (vec A) = A := rfl

omit [Fintype ι] [Fintype κ] in
private theorem vec_mat (x : Fr ι κ) : vec (mat x) = x := rfl

private theorem norm_sq (x : Fr ι κ) : ‖x‖^2 = ((mat x) * (mat x)ᵀ).trace := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  simp only [Real.norm_eq_abs,sq_abs]
  simp only [pow_two,Matrix.trace,diag_apply,
    Matrix.mul_apply,Matrix.transpose_apply,mat,pack_apply]

private def rightLin [DecidableEq κ] [DecidableEq β]
    (A : Matrix κ β ℝ) (h : Aᵀ * A = 1) (h' : A * Aᵀ = 1) :
    Fr ι κ ≃ₗᵢ[ℝ] Fr ι β where
  toFun x := vec (mat x * A)
  invFun x := vec (mat x * Aᵀ)
  left_inv x := by dsimp only; rw [mat_vec,Matrix.mul_assoc,h',Matrix.mul_one,vec_mat]
  right_inv x := by dsimp only; rw [mat_vec,Matrix.mul_assoc,h,Matrix.mul_one,vec_mat]
  map_add' x y := by
    change vec ((mat x + mat y) * A) = _
    rw [Matrix.add_mul]
    rfl
  map_smul' a x := by
    change vec ((a • mat x) * A) = _
    rw [Matrix.smul_mul]
    rfl
  norm_map' x := by
    have hn : ‖vec (mat x * A)‖^2 = ‖x‖^2 := by
      rw [norm_sq,norm_sq,mat_vec,Matrix.transpose_mul,Matrix.mul_assoc,
        ← Matrix.mul_assoc A,h',Matrix.one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hn

private theorem mat_gauss :
    MeasurePreserving (mat (ι := ι) (κ := κ)) (stdGaussian (Fr ι κ)) (law ι κ) := by
  have hm : Measurable (mat (ι := ι) (κ := κ)) :=
    measurable_pack.comp (by fun_prop)
  refine ⟨hm,?_⟩
  rw [← map_pi_eq_stdGaussian,Measure.map_map hm (by fun_prop)]
  rfl

theorem rightOrtho [DecidableEq κ] [DecidableEq β]
    (A : Matrix κ β ℝ) (h : Aᵀ * A = 1) (h' : A * Aᵀ = 1) :
    MeasurePreserving (fun G : Matrix ι κ ℝ => G * A) (law ι κ) (law ι β) := by
  let e : Fr ι κ ≃ₗᵢ[ℝ] Fr ι β := rightLin A h h'
  have he : MeasurePreserving e (stdGaussian (Fr ι κ)) (stdGaussian (Fr ι β)) :=
    ⟨e.continuous.measurable,stdGaussian_map e⟩
  have hm : Measurable (fun G : Matrix ι κ ℝ => G * A) :=
    (continuous_id.matrix_mul (continuous_const (y := A) (X := Matrix ι κ ℝ))).measurable
  refine ⟨hm,?_⟩
  rw [← (mat_gauss (ι := ι) (κ := κ)).map_eq,Measure.map_map hm mat_gauss.measurable]
  exact (mat_gauss.comp he).map_eq

theorem right [DecidableEq κ] (V : Ortho κ) :
    MeasurePreserving (fun G : Matrix ι κ ℝ => G * V.val) (law ι κ) (law ι κ) :=
  rightOrtho V.val (orth V) (orth' V)

theorem left [DecidableEq ι] (U : Ortho ι) :
    MeasurePreserving (fun G : Matrix ι κ ℝ => U.val * G) (law ι κ) (law ι κ) := by
  have hp := (rightOrtho (ι := κ) U.valᵀ (by rw [transpose_transpose,orth'])
    (by rw [transpose_transpose,orth])).comp transpose
  simpa only [Function.comp_def,Matrix.transpose_mul,Matrix.transpose_transpose] using
    transpose.comp hp

theorem splitCols [DecidableEq κ] [DecidableEq α] [DecidableEq β]
    (A : Matrix κ α ℝ) (B : Matrix κ β ℝ)
    (h : (fromCols A B)ᵀ * fromCols A B = 1)
    (h' : fromCols A B * (fromCols A B)ᵀ = 1) :
    MeasurePreserving (fun G : Matrix ι κ ℝ => (G * A, G * B))
      (law ι κ) ((law ι α).prod (law ι β)) :=
  splitSumCols.comp (rightOrtho (fromCols A B) h h')

end TR03.Gauss
