module

public import LogRank.PairedEnergy
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Positive real Gaussian kernels on arbitrary finite point
lists. No assumption of distinctness or nonsingular Gram matrices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ}

omit [Fintype I] in
theorem outer (z : I → ℝ) : (vecMulVec z z).PosSemidef := by
  simpa using posSemidef_vecMulVec_self_star z

omit [Fintype I] in
theorem powers (h : A.PosSemidef) (n : ℕ) :
    (A.map (fun z => z^n)).PosSemidef := by
  induction n with
  | zero =>
    rw [show A.map (fun z => z^0) = vecMulVec (fun _ => (1:ℝ)) (fun _ => (1:ℝ)) by
      ext i j; simp [vecMulVec_apply]]
    exact outer _
  | succ n ih =>
    have he : A.map (fun z => z^(n+1)) = (A.map (fun z => z^n)).hadamard A := by
      ext i j
      simp [pow_succ]
    rw [he]
    exact ih.hadamard h

theorem exp_pos (h : A.PosSemidef) :
    (A.map Real.exp).PosSemidef := by
  apply posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · refine IsHermitian.ext fun i j => ?_
    have hs : A j i = A i j := congrFun (congrFun (sym h) i) j
    simp [hs]
  intro u
  let C (n : ℕ) := ((n.factorial:ℝ)⁻¹) • A.map (fun z => z^n)
  have hh : HasSum (fun n => star u ⬝ᵥ C n *ᵥ u) (star u ⬝ᵥ A.map Real.exp *ᵥ u) := by
    simp only [dotProduct,mulVec,Matrix.map_apply]
    refine hasSum_sum (fun i _ => HasSum.mul_left _ (hasSum_sum fun j _ =>
      HasSum.mul_right _ ?_))
    simpa only [C,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,div_eq_inv_mul,
      Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (A i j)
  apply HasSum.nonneg _ hh
  intro n
  exact ((powers h n).smul (show 0 ≤ (n.factorial:ℝ)⁻¹ by positivity)).dotProduct_mulVec_nonneg _

def gauss (a : ℝ) (x y : Z → ℝ) : ℝ :=
  exp (-a/2 * ((x-y) ⬝ᵥ (x-y)))

def kernel (a : ℝ) (z : X → Z → ℝ) : Matrix X X ℝ :=
  Matrix.of fun i j => gauss a (z i) (z j)

theorem g_split (a : ℝ) (x y : Z → ℝ) :
    gauss a x y = exp (-a/2 * (x ⬝ᵥ x)) * exp (-a/2 * (y ⬝ᵥ y)) *
      exp (a * (x ⬝ᵥ y)) := by
  rw [gauss,← Real.exp_add,← Real.exp_add,sub_dotProduct,dotProduct_sub,
    dotProduct_sub,dotProduct_comm y x]
  congr 1
  ring

theorem g_diag (a : ℝ) (x : Z → ℝ) : gauss a x x = 1 := by simp [gauss]

theorem g_flip (a : ℝ) (x y : Z → ℝ) : gauss a x y = gauss a y x := by
  rw [g_split,g_split,dotProduct_comm x y,mul_comm (exp _)]

theorem kernel_pos (ha : 0 ≤ a) (z : X → Z → ℝ) : (kernel a z).PosSemidef := by
  let s := fun i => exp (-a/2 * (z i ⬝ᵥ z i))
  let M := Matrix.of z
  have hm : (M*Mᵀ).PosSemidef := by
    simpa only [transpose_transpose] using transpose_pos Mᵀ
  have he : kernel a z = (vecMulVec s s).hadamard ((a • (M*Mᵀ)).map Real.exp) := by
    ext i j
    simp only [kernel,Matrix.of_apply,g_split,s,hadamard_apply,vecMulVec_apply,
      Matrix.map_apply,Matrix.smul_apply,smul_eq_mul]
    rfl
  rw [he]
  exact (outer s).hadamard (exp_pos (hm.smul ha))

omit [Fintype X] in
theorem square_positive (p : X → ℝ) {K : Matrix X X ℝ} (hk : K.PosSemidef) :
    (squareAt p K).PosSemidef := by
  have h := (outer (fun i => √(p i))).hadamard hk
  exact h

theorem g_add (a b : ℝ) (x y : Z → ℝ) :
    gauss a x y * gauss b x y = gauss (a+b) x y := by
  simp only [gauss,← Real.exp_add]
  congr 1
  ring

end LogRank.Angle
