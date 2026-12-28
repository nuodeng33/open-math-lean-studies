import GramFamily

open Polynomial TraceCost
open Matrix (trace)
open scoped Classical
noncomputable section
namespace BoundaryGram

open Matrix

variable {K : Type} [Field K] {Z : Type} [Fintype Z]

abbrev I (Z : Type) := Option Z ⊕ Option Z

def vec (x : Z → K) : Option Z → K
  | none => 1
  | some i => x i

def left (x : Z → K) : I Z → K := Sum.elim (vec x) 0
def right (x : Z → K) : I Z → K := Sum.elim 0 (vec x)

def direction (Z : Type) (θ : K) : Matrix (I Z) (I Z) K :=
  fromBlocks 0 0 (diagonal fun i => match i with
    | none => θ
    | some _ => 1) 0

def start (x y : Z → K) := vecMulVec (left x) (right y)
def inside (x : Z → K) := vecMulVec (left x) (left (0 : Z → K))

theorem cross (x y : Z → K) : right y ⬝ᵥ left x = 0 := by
  simp [dotProduct,Fintype.sum_sum_type,left,right]

theorem dot (x y : Z → K) : left x ⬝ᵥ left y = 1 + x ⬝ᵥ y := by
  simp [dotProduct,Fintype.sum_sum_type,left,Fintype.sum_option,vec]

theorem orth (x y : Z → K) : start x y * start x y = 0 := by
  rw [start,vecMulVec_mul_vecMulVec,cross,zero_smul,vecMulVec_zero]

theorem constant (x : Z → K) : inside x * inside x = inside x := by
  simp [inside,vecMulVec_mul_vecMulVec,dot]

theorem contains (x y : Z → K) : inside x * start x y = start x y := by
  simp [inside,start,vecMulVec_mul_vecMulVec,dot]

theorem kills (x y : Z → K) : start x y * inside x = 0 := by
  rw [inside,start,vecMulVec_mul_vecMulVec,cross,zero_smul,vecMulVec_zero]

theorem trace_zero (x y : Z → K) : trace (start x y) = 0 := by
  rw [start,trace_vecMulVec,dotProduct_comm,cross]

theorem pair (x y : Z → K) (θ : K) :
    right y ⬝ᵥ (direction Z θ *ᵥ left x) = θ + x ⬝ᵥ y := by
  rw [direction,fromBlocks_mulVec,dotProduct_comm x y]
  simp [dotProduct,Fintype.sum_sum_type,Fintype.sum_option,
    left,right,Function.comp_def,vec,mulVec_diagonal]

theorem powers {α : Type} [Fintype α] [DecidableEq α] (x y : α → K) (q : ℕ) :
    (vecMulVec x y)^(q+1) = (y ⬝ᵥ x)^q • vecMulVec x y := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ _ (q+1),ih,Matrix.smul_mul,vecMulVec_mul_vecMulVec,vecMulVec_smul,
      smul_smul,pow_succ]

/-- The same direction works for every input pair. No eigenvalues
or dot products are included as input to the matrices. -/
theorem small_trace (x y : Z → K) (θ : K) (q : ℕ) :
    trace ((start x y * direction Z θ)^(q+1)) = (θ+x ⬝ᵥ y)^(q+1) := by
  rw [start,vecMulVec_mul,powers,Matrix.trace_smul,trace_vecMulVec,
    dotProduct_comm (left x),← dotProduct_mulVec,pair,smul_eq_mul,pow_succ]

def sample [CharZero K] (q : ℕ) (x y : Z → K) (θ : K) :
    Input (start x y) (direction Z θ) 1 q :=
  chart (direction Z θ) (orth x y) (constant x) (contains x y) (kills x y) (trace_zero x y) q

end BoundaryGram
end
