module

public import LogRank.GaussianMatch

/-! Tensor the two matching maps before selecting measurements.
The common linear map on the right can mix any tensor coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


def copies (d : ℕ) (A : Matrix I J ℝ) : Matrix (Fin d → I) (Fin d → J) ℝ :=
  Matrix.of fun i j => ∏ k, A (i k) (j k)

omit [Fintype I] [Fintype J] in
theorem copies_t (d : ℕ) (A : Matrix I J ℝ) : (copies d A)ᵀ = copies d Aᵀ := rfl

omit [Fintype I] [Fintype J] in
theorem copies_scale (d : ℕ) (a : ℝ) (A : Matrix I J ℝ) :
    copies d (a • A) = (a^d) • copies d A := by
  ext i j
  simp [copies,Finset.prod_mul_distrib]

omit [Fintype I] [Fintype X] in
theorem copies_mul (d : ℕ) (A : Matrix I J ℝ) (B : Matrix J X ℝ) :
    copies d A * copies d B = copies d (A*B) := by
  ext i j
  simp only [copies,Matrix.mul_apply,Matrix.of_apply,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : Fin d => J)
    fun k r => A (i k) r * B r (j k)).symm

def viewAt {d : ℕ} (T : Matrix (Fin d → I) Y ℝ) (A : Matrix J I ℝ) :=
  copies d A * T

def testAt {d : ℕ} (T : Matrix (Fin d → I) Y ℝ) (M : X → Matrix I I ℝ) (x : X) :=
  Tᵀ * copies d (M x) * T

omit [Fintype Y] in
theorem view_mul {d : ℕ} (T : Matrix (Fin d → I) Y ℝ) (A B : Matrix J I ℝ) :
    (viewAt T A)ᵀ * viewAt T B = Tᵀ * copies d (Aᵀ*B) * T := by
  rw [viewAt,viewAt,transpose_mul,copies_t,Matrix.mul_assoc,← Matrix.mul_assoc (copies d Aᵀ),
    copies_mul,Matrix.mul_assoc]

variable {K : Matrix X X ℝ} {U₀ V₀ : X → Matrix J I ℝ}

omit [Fintype X] [Fintype Y] in
theorem Match.view {d : ℕ} (h : Match K U₀ V₀) (T : Matrix (Fin d → I) Y ℝ) :
    Match (K.map (· ^ d)) (fun x => viewAt T (U₀ x)) (fun x => viewAt T (V₀ x)) := by
  intro x y
  rw [view_mul,view_mul,h x y,copies_scale,Matrix.map_apply,Matrix.mul_smul,Matrix.smul_mul]

omit [Fintype X] in
theorem k_power (t : ℝ) (z : X → Z → ℝ) (d : ℕ) :
    (kernel t z).map (· ^ d) = kernel (d*t) z := by
  ext i j
  simp only [kernel,Matrix.of_apply,Matrix.map_apply,gauss,← Real.exp_natCast_mul]
  congr 1
  ring

end LogRank.Angle
