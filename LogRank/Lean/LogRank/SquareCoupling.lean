module

public import LogRank.TransportBlocks

/-! In a diagonal block the conjugated matrix is a weighted
sum over labels. No division by small marginal probabilities. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

variable {B₀ D₀ : X → Matrix I I ℝ} {K L : Matrix X X ℝ} [DecidableEq X] [DecidableEq I]

theorem right_entry (B : X → Matrix I I ℝ) (K : Matrix X X ℝ)
    (i j : I) (x y : X) :
    (blockDiagonal B * liftM I K) (i,x) (j,y) = B x i j * K x y := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,blockDiagonal_apply,liftM,ite_mul,mul_ite]

theorem left_entry (B : X → Matrix I I ℝ) (K : Matrix X X ℝ)
    (i j : I) (x y : X) :
    (liftM I K * blockDiagonal B) (i,x) (j,y) = K x y * B y i j := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,blockDiagonal_apply,liftM,ite_mul,mul_ite]

theorem middle_entry (B : X → Matrix I I ℝ) (h : Lᵀ=L) (i j : I) (x : X) :
    (liftM I L * blockDiagonal B * liftM I L) (i,x) (j,x) =
      ∑ y, L x y ^ 2 * B y i j := by
  have h' (y : X) : L y x = L x y := congrFun (congrFun h x) y
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [left_entry]
  simp only [liftM,Matrix.of_apply,mul_ite,mul_zero,← ite_sum_zero]
  rw [sum_ite_eq' _ j,ite_eq_left (mem_univ _)]
  exact sum_congr rfl fun y _ => by rw [h']; ring

theorem right_trace (B : X → Matrix I I ℝ) (K : Matrix X X ℝ) :
    (blockDiagonal B * liftM I K).trace = ∑ x, K x x * (B x).trace := by
  simp only [Matrix.trace,diag_apply,Fintype.sum_prod_type_right,right_entry,mul_sum,mul_comm]

omit [DecidableEq I] in
theorem block_test (D : X → Matrix I I ℝ) (M : Matrix (I × X) (I × X) ℝ) :
    (blockDiagonal D * M).trace = ∑ x, (D x * M.submatrix (fun i => (i,x))
      (fun i => (i,x))).trace := by
  simp [Matrix.trace,diag_apply,Matrix.mul_apply,Fintype.sum_prod_type_right,
    blockDiagonal_apply,ite_mul]

def atLabel (K L : Matrix X X ℝ) (B : X → Matrix I I ℝ) (x : X) :=
  K x x • B x - ∑ y, L x y ^ 2 • B y

theorem diagonal_cost (B D : X → Matrix I I ℝ) (K : Matrix X X ℝ) (h : Lᵀ=L) :
    (blockDiagonal D * (blockDiagonal B * liftM I K -
      liftM I L * blockDiagonal B * liftM I L)).trace =
        ∑ x, (D x * atLabel K L B x).trace := by
  rw [block_test]
  refine sum_congr rfl fun x _ => ?_
  congr 2
  ext i j
  simp only [submatrix_apply,Matrix.sub_apply,right_entry,middle_entry _ h,
    atLabel,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,mul_comm]

theorem coupled (hb : ∀ x, (B₀ x).PosSemidef) (hl : L.PosSemidef)
    (hd : ∀ x, short (D₀ x)) (hh : L*L=K)
    (U V : Matrix J (I × X) ℝ)
    (h : liftM I K * blockDiagonal B₀ = Uᵀ*V) :
    (∑ x, (D₀ x * atLabel K L B₀ x).trace)^2 ≤
      9*(mass U * mass V - (∑ x, K x x * (B₀ x).trace)^2) := by
  have he : liftM I L * liftM I L = liftM I K := by rw [← lift_product,hh]
  have hu := factor_gap (block_pos hb) (lift_pos hl) (block_short hd) he U V h
  rwa [right_trace,diagonal_cost _ _ _ (sym hl)] at hu

end LogRank.Angle
