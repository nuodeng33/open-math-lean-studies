module

public import LogRank.QuadraticProxy

/-! Both weighted centering operators kill constants. In particular
the residual rank never exceeds the original bit rank for either color. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {W : X → Y → ℝ} {p u : X → ℝ} {q v : Y → ℝ}
    {f : X → Y → Bool} {b : Bool} {H : ℕ}

open Matrix

def meanMatrix (p : X → ℝ) : Matrix X X ℝ :=
  Matrix.of (fun _ x => p x / Fintype.card X)

omit [Nonempty X] [Nonempty Y] [Fintype Y] in
theorem mean_left (p : X → ℝ) (A : Matrix X Y ℝ) (x y) :
    (meanMatrix p * A) x y = field (Function.swap A) p y := by
  rw [Matrix.mul_apply,field,avg,sum_div]
  exact sum_congr rfl fun i _ => by simp only [meanMatrix,of_apply,Function.swap]; ring

omit [Nonempty X] [Nonempty Y] [Fintype X] in
theorem mean_right (q : Y → ℝ) (A : Matrix X Y ℝ) (x y) :
    (A * (meanMatrix q)ᵀ) x y = field A q x := by
  unfold field avg
  rw [Matrix.mul_apply,sum_div]
  exact sum_congr rfl fun i _ => by simp only [meanMatrix,of_apply,transpose_apply]; ring

omit [Nonempty X] [Nonempty Y] in
theorem double_center [DecidableEq X] [DecidableEq Y] (p : X → ℝ) (q : Y → ℝ)
    (W : X → Y → ℝ) :
    (meanMatrix p - 1) * Matrix.of W * (1 - (meanMatrix q)ᵀ) =
      Matrix.of (residual W p q) := by
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul,
    Matrix.mul_assoc]
  ext i j
  simp only [Matrix.sub_apply,mean_left,mean_right,Matrix.of_apply,residual]
  have he : field (Function.swap ((Matrix.of W)*(meanMatrix q)ᵀ)) p j =
      expectation W p q := by
    rw [expectation_field,field]
    simp only [Function.swap,mean_right]
    rfl
  rw [he]
  change field (Function.swap W) p j - W i j - (expectation W p q - field W q i) = _
  ring

omit [Nonempty Y] in
theorem constant_killed [DecidableEq X] (hp : Law p) (Y : Type) :
    (meanMatrix p - 1) * Matrix.of (fun (_ : X) (_ : Y) => (1:ℝ)) = 0 := by
  rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero]
  ext i j
  rw [mean_left,field,avg]
  simp only [Function.swap,Matrix.of_apply,mul_one,hp.total,div_self (by positivity :
    (Fintype.card X:ℝ) ≠ 0)]

omit [Nonempty Y] in
theorem residual_rank (hp : Law p) (q : Y → ℝ) (f : X → Y → Bool) (b : Bool) :
    (Matrix.of (residual (bad f b) p q)).rank ≤ (bitMatrix f).rank := by
  classical
  let L := meanMatrix p - 1
  let A := bitMatrix f
  have hz : (L * Matrix.of (bad f b)).rank ≤ A.rank := by
    cases b
    · have he : Matrix.of (bad f false) = A := by
        ext x y
        cases hf : f x y <;> simp [A,SparsePhase.entry,hf]
      rw [he]
      exact rank_mul_le_right _ _
    have he : Matrix.of (bad f true) = Matrix.of (fun _ _ => 1) - A := by
      ext x y
      cases hf : f x y <;> simp [A,SparsePhase.entry,hf]
    rw [he,Matrix.mul_sub,show L * Matrix.of (fun (_ : X) (_ : Y) => (1:ℝ)) = 0 from
      constant_killed hp Y,zero_sub,← Matrix.neg_mul]
    exact rank_mul_le_right _ _
  rw [← double_center]
  exact (rank_mul_le_left _ _).trans hz

end LogRank.Signal
