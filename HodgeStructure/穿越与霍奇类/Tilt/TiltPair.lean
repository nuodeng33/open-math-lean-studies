import TiltRadical

namespace TiltChoice
open Matrix Finset
noncomputable section

variable {I : Type*} [Fintype I] {Q : Matrix I I ℝ} {x y : I → ℝ}

variable {W : Type*} [Fintype W]

def recombine (P : I → Matrix W W ℝ) (x : I → ℝ) := ∑ i, x i • P i

variable [DecidableEq I]

def raw (P T : I → Matrix W W ℝ) (b : ℝ) (s : I → ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j => Matrix.trace (P i * T j) - b * s i * (if i = j then 1 else 0)

def shape (P T : I → Matrix W W ℝ) (b : ℝ) (s : I → ℝ) :=
  ((2:ℝ)⁻¹) • (raw P T b s + (raw P T b s)ᵀ)

omit [Fintype I] in
theorem symmetric (P T : I → Matrix W W ℝ) (b : ℝ) (s : I → ℝ) :
    (shape P T b s).IsSymm := by
  unfold Matrix.IsSymm
  simp [shape,add_comm]

omit [Fintype I] in
theorem diag_entry (P T : I → Matrix W W ℝ) (b : ℝ) (s : I → ℝ) (i : I) :
    shape P T b s i i = Matrix.trace (P i * T i) - b * s i := by
  change (2:ℝ)⁻¹ * (raw P T b s i i + raw P T b s i i) = _
  have he : raw P T b s i i = (P i * T i).trace - b * s i := by
    unfold raw
    rw [Matrix.of_apply,ite_eq_left rfl,mul_one]
  rw [he]
  ring

omit [DecidableEq I] in
theorem transposed (Q : Matrix I I ℝ) (x : I → ℝ) :
    cost Qᵀ x = cost Q x := by
  unfold cost
  rw [Matrix.mulVec_transpose,Matrix.dotProduct_mulVec x Q x,dotProduct_comm]

theorem shaped (P T : I → Matrix W W ℝ) (b : ℝ) (s x : I → ℝ) :
    cost (shape P T b s) x = cost (raw P T b s) x := by
  have h := transposed (raw P T b s) x
  unfold shape cost at *
  rw [Matrix.smul_mulVec,Matrix.add_mulVec,dotProduct_smul,dotProduct_add,h,smul_eq_mul]
  ring

theorem cost_trace (P T : I → Matrix W W ℝ) (b : ℝ) (s x : I → ℝ) :
    cost (shape P T b s) x =
      Matrix.trace (recombine P x * recombine T x) - b * (∑ i, s i * (x i)^2) := by
  rw [shaped]
  unfold cost raw recombine
  simp only [Matrix.mulVec,dotProduct,Matrix.of_apply,Finset.sum_mul,Finset.mul_sum,
    Matrix.trace_sum,smul_mul_assoc,mul_smul_comm,trace_smul,smul_eq_mul,
    sub_mul,mul_sub,Finset.sum_sub_distrib]
  simp [ite_mul,mul_ite]
  apply congrArg₂ (· - ·)
  · conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  · refine sum_congr rfl fun _ _ => ?_
    ring

end
end TiltChoice
