import LineMatrix

noncomputable section
namespace LineCost
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def primitiveGram (C : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => 4 * C i j - 2

theorem gramDet (C : Matrix ι ι ℝ) :
    2 * (primitiveGram C).det = 4 ^ Fintype.card ι * (pol C).det := by
  let A : Matrix Unit Unit ℝ := Matrix.of fun _ _ => 2
  let U : Matrix ι Unit ℝ := ray (fun _ => 1)
  have ha : A.det = 2 := by rw [det_unique]; rfl
  let : Invertible A.det := invertibleOfNonzero (by rw [ha]; norm_num)
  let := Matrix.invertibleOfDetInvertible A
  have e : primitiveGram C = (4:ℝ) • (C - U * ⅟A * Uᵀ) := by
    ext i j
    simp [primitiveGram, Matrix.invOf_eq_nonsing_inv, Matrix.inv_subsingleton,
      Matrix.mul_apply, U, A, ray]
    ring
  change _ = _ * det (fromBlocks A Uᵀ U C)
  rw [e,det_smul,det_fromBlocks₁₁,ha]
  ring

set_option synthInstance.maxSize 512

theorem gram18 : (primitiveGram C18).det = 2 ^ 35 * 180900 := by
  have hc : Fintype.card Lines = 18 := by simp [Lines]
  have e := gramDet C18
  rw [hc,disc] at e
  linarith

abbrev Input := Lines ⊕ Fin 3

def extra : Matrix (Fin 3) (Fin 3) ℝ := !![-2,0,0; 0,1,0; 0,0,1]

def totalGram : Matrix Input Input ℝ := join (primitiveGram C18) extra

theorem totalDet : totalGram.det = -(2 ^ 36 * 180900) := by
  have e : extra.det = -2 := by norm_num [extra,det_fin_three]
  rw [totalGram, join, det_fromBlocks_zero₂₁, gram18, e]
  norm_num

theorem realVolume (P G : Matrix Input Input ℝ) (hg : G.det = -2)
    (he : Pᵀ * G * P = totalGram) : (2 * P.det)^2 = 2 ^ 37 * 180900 := by
  have hv := congrArg Matrix.det he
  rw [det_mul, det_mul, det_transpose, hg, totalDet] at hv
  nlinarith only [hv]

end LineCost
