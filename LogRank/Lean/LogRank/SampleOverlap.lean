module

public import LogRank.SampleCovariance

/-! Entropy comparison in two eigenbases, including zero eigenvalues. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Moment

open Finset Matrix Real
variable {I J Y : Type} [Fintype I] [Fintype J]
  {U V T : Finset Y} {K : ℝ} {w : Y → I → ℝ}

variable [DecidableEq I]

def turn (A : Spectrum w U) (B : Spectrum w V) := B.frameᵀ * A.frame

theorem turn_right (A : Spectrum w U) (B : Spectrum w V) :
    turn A B * (turn A B)ᵀ = 1 := by
  rw [turn,transpose_mul,transpose_transpose,Matrix.mul_assoc,
    ← Matrix.mul_assoc A.frame,A.right,Matrix.one_mul,B.left]

theorem turn_left (A : Spectrum w U) (B : Spectrum w V) :
    (turn A B)ᵀ * turn A B = 1 := by
  rw [turn,transpose_mul,transpose_transpose,Matrix.mul_assoc,
    ← Matrix.mul_assoc B.frame,B.right,Matrix.one_mul,A.left]

theorem turn_row (A : Spectrum w U) (B : Spectrum w V) (i : I) :
    ∑ j, (turn A B i j)^2 = 1 := by
  simpa only [Matrix.mul_apply,transpose_apply,one_apply_eq,sq] using
    congrFun (congrFun (turn_right A B) i) i

theorem turn_col (A : Spectrum w U) (B : Spectrum w V) (j : I) :
    ∑ i, (turn A B i j)^2 = 1 := by
  simpa only [Matrix.mul_apply,transpose_apply,one_apply_eq,sq] using
    congrFun (congrFun (turn_left A B) j) j

def score (A : Spectrum w U) (y : Y) :=
  -∑ j, log (A.val j) * (A.frame.col j ⬝ᵥ w y)^2

theorem score_self (A : Spectrum w U) : avg U (score A) = entropy A.val := by
  unfold score entropy
  rw [avg_neg,avg_sum]
  simp only [avg_mul,A.coordinate]
  simp only [mul_comm]

theorem score_other (A : Spectrum w U) (B : Spectrum w V) :
    avg V (score A) = -∑ i, ∑ j,
      (B.val i * log (A.val j)) * (turn A B i j)^2 := by
  unfold score
  rw [avg_neg,avg_sum,sum_comm (f := fun i j =>
    (B.val i * log (A.val j)) * (turn A B i j)^2)]
  simp only [avg_mul,B.ray,Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  have he : turn A B i j = A.frame.col j ⬝ᵥ B.frame.col i := by
    rw [dotProduct_comm]; rfl
  rw [he]; ring

theorem turn_zero (A : Spectrum w U) (B : Spectrum w V) (hu : U.Nonempty) (h : V ⊆ U)
    (i j : I) (hj : A.val j = 0) (hi : B.val i ≠ 0) :
    turn A B i j = 0 := by
  have hv := avg_zero_subset hu h (fun y => sq_nonneg (A.frame.col j ⬝ᵥ w y))
    ((A.coordinate j).trans hj)
  rw [B.ray] at hv
  have hz := (single_le_sum (s := univ)
    (fun i _ => mul_nonneg (B.nonneg i) (sq_nonneg (A.frame.col j ⬝ᵥ B.frame.col i)))
    (mem_univ i)).trans_eq hv
  have he := le_antisymm hz (mul_nonneg (B.nonneg i) (sq_nonneg _))
  have hx := sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left hi)
  rw [dotProduct_comm] at hx
  exact hx

def gap (A : Spectrum w U) (B : Spectrum w V) :=
  ∑ i, ∑ j, (√(B.val i) - √(A.val j))^2 * (turn A B i j)^2

theorem gap_nonneg (A : Spectrum w U) (B : Spectrum w V) : 0 ≤ gap A B :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem gap_bill (A : Spectrum w U) (B : Spectrum w V)
    (hu : U.Nonempty) (hv : V.Nonempty) (h : V ⊆ U)
    (hw : ∀ y, w y ⬝ᵥ w y = 1) :
    gap A B ≤ avg V (score A) - entropy B.val := by
  let f (i j : I) := B.val i * log (B.val i) - B.val i * log (A.val j) - B.val i + A.val j
  have hb (i j : I) : (√(B.val i) - √(A.val j))^2 * (turn A B i j)^2 ≤
      f i j * (turn A B i j)^2 := by
    rcases (A.nonneg j).eq_or_lt with hz|hz
    · by_cases hi : B.val i = 0
      · simp [f,hi,← hz]
      rw [turn_zero A B hu h i j hz.symm hi]
      simp
    exact mul_le_mul_of_nonneg_right (sqrt_bill (B.nonneg i) hz) (sq_nonneg _)
  apply le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => hb i j)
  have hs : (∑ i, ∑ j, A.val j * (turn A B i j)^2) = 1 := by
    rw [sum_comm]
    simp only [← Finset.mul_sum,turn_col,mul_one,A.total hu hw]
  rw [score_other A B,entropy]
  simp only [f,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib]
  rw [hs]
  simp only [← Finset.mul_sum,turn_row,mul_one,B.total hv hw]
  linarith only

end LogRank.Moment
