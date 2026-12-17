module

public import PhysicalK
public import SpectralGap
public import Mathlib.Tactic.Group

@[expose] public section

/-! Exact spectral transport from the logarithmic-derivative K pencil back
to the original collocation/stiff-limit matrix. -/
open Matrix Polynomial

namespace IE28
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def cm : Matrix ι ι ℝ →+* Matrix ι ι ℂ := Complex.ofRealHom.mapMatrix

def realDiagUnit (d : ι → ℝ) (hd : ∀ i, d i ≠ 0) : (Matrix ι ι ℝ)ˣ where
  val := diagonal d
  inv := diagonal (fun i => (d i)⁻¹)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    simpa only [mul_inv_cancel₀ (hd _)] using
      (Matrix.diagonal_one : diagonal (1 : ι → ℝ) = 1)
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    simpa only [inv_mul_cancel₀ (hd _)] using
      (Matrix.diagonal_one : diagonal (1 : ι → ℝ) = 1)

private theorem unit_stiff_charpoly (Q K S D : (Matrix ι ι ℂ)ˣ)
    (hQ : Q⁻¹ = S * K * S⁻¹) (hC : D⁻¹ * S = S * D⁻¹) :
    ((1 : Matrix ι ι ℂ) - (↑(D⁻¹ * Q) : Matrix ι ι ℂ)).charpoly =
      ((1 : Matrix ι ι ℂ) - (↑((D*K)⁻¹) : Matrix ι ι ℂ)).charpoly := by
  let T := S * D⁻¹
  have h0 : Q = S * K⁻¹ * S⁻¹ := by
    rw [← inv_inv Q, hQ]
    group
  have h : D⁻¹ * Q = T * (D*K)⁻¹ * T⁻¹ := by
    calc
      _ = (D⁻¹ * S) * K⁻¹ * S⁻¹ := by rw [h0]; group
      _ = _ := by rw [hC]; dsimp [T]; group
  rw [h]
  have H : (1 : Matrix ι ι ℂ) - (↑(T * (D*K)⁻¹ * T⁻¹) : Matrix ι ι ℂ) =
      (↑T : Matrix ι ι ℂ) * ((1 : Matrix ι ι ℂ) - (↑((D*K)⁻¹) : Matrix ι ι ℂ)) *
        (↑(T⁻¹) : Matrix ι ι ℂ) := by
    simp only [Units.val_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, T.mul_inv]
  rw [H, Matrix.coe_units_inv T]
  exact Matrix.charpoly_units_conj T _

theorem physical_stiff_charpoly (c : ι → ℝ) (hc : Function.Injective c)
    (hn : ∀ i, c i ≠ 0) (d : ι → ℝ) (hd : ∀ i, d i ≠ 0) :
    ((1 : Matrix ι ι ℂ) - cm ((diagonal d)⁻¹ * collocationQ c)).charpoly =
      ((1 : Matrix ι ι ℂ) - (cm (diagonal d * physicalK c))⁻¹).charpoly := by
  let D₀ := realDiagUnit d hd
  have hS (i : ι) : CSWeight c i ≠ 0 := mul_ne_zero (hn i) (baryDenom_ne c hc i)
  let S₀ := realDiagUnit (CSWeight c) hS
  let D : (Matrix ι ι ℂ)ˣ := Units.map cm.toMonoidHom D₀
  let S : (Matrix ι ι ℂ)ˣ := Units.map cm.toMonoidHom S₀
  have hQ' : cm (collocationQ c) * cm (nodalInverse c) = 1 := by
    rw [← map_mul, collocation_mul_nodalInverse c hc hn, map_one]
  let Q : (Matrix ι ι ℂ)ˣ :=
    ⟨cm (collocationQ c), cm (nodalInverse c), hQ', mul_eq_one_comm.mp hQ'⟩
  let K : (Matrix ι ι ℂ)ˣ := S⁻¹ * Q⁻¹ * S
  have hK : (↑K : Matrix ι ι ℂ) = cm (physicalK c) := by
    have h := congrArg cm (collocation_inverse_diagonal_similarity c hc hn)
    rw [collocation_inverse_eq c hc hn, map_mul, map_mul] at h
    change (↑(Q⁻¹) : Matrix ι ι ℂ) =
        (↑S : Matrix ι ι ℂ) * cm (physicalK c) * (↑(S⁻¹) : Matrix ι ι ℂ) at h
    change (↑(S⁻¹) : Matrix ι ι ℂ) * (↑(Q⁻¹) : Matrix ι ι ℂ) * (↑S : Matrix ι ι ℂ) = _
    rw [h]
    calc
      _ = ((↑(S⁻¹) : Matrix ι ι ℂ) * (↑S : Matrix ι ι ℂ)) * cm (physicalK c) *
        ((↑(S⁻¹) : Matrix ι ι ℂ) * (↑S : Matrix ι ι ℂ)) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [S.inv_mul, Matrix.one_mul, Matrix.mul_one]
  have hC : D⁻¹ * S = S * D⁻¹ := by
    apply Units.ext
    change cm (diagonal (fun i => (d i)⁻¹)) * cm (diagonal (CSWeight c)) =
      cm (diagonal (CSWeight c)) * cm (diagonal (fun i => (d i)⁻¹))
    rw [← map_mul, ← map_mul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 2
    funext i
    exact mul_comm _ _
  have hQ : Q⁻¹ = S * K * S⁻¹ := by dsimp [K]; group
  have h := unit_stiff_charpoly Q K S D hQ hC
  have hDinv : (↑(D⁻¹) : Matrix ι ι ℂ) = cm ((diagonal d)⁻¹) := by
    change cm (↑(D₀⁻¹) : Matrix ι ι ℝ) = cm ((↑D₀ : Matrix ι ι ℝ)⁻¹)
    rw [Matrix.coe_units_inv]
  rw [Units.val_mul, hDinv, show (↑Q : Matrix ι ι ℂ) = cm (collocationQ c) from rfl,
    ← map_mul, Matrix.coe_units_inv, Units.val_mul, hK,
    show (↑D : Matrix ι ι ℂ) = cm (diagonal d) from rfl, ← map_mul] at h
  exact h

theorem physical_stiff_radius (c : ι → ℝ) (hc : Function.Injective c)
    (hn : ∀ i, c i ≠ 0) (d : ι → ℝ) (hd : ∀ i, d i ≠ 0) :
    rootRadius ((1 : Matrix ι ι ℂ) - cm ((diagonal d)⁻¹ * collocationQ c)) =
      rootRadius ((1 : Matrix ι ι ℂ) - (cm (diagonal d * physicalK c))⁻¹) := by
  unfold rootRadius
  rw [physical_stiff_charpoly c hc hn d hd]

#print axioms IE28.physical_stiff_charpoly
#print axioms IE28.physical_stiff_radius

end
end IE28
