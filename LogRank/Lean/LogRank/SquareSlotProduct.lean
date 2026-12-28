module

public import LogRank.SquareSlotPrune

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {Z I : Type} [Fintype Z] {d n : ℕ} {f g : Key Z d → ℝ}

theorem slice_product (h : Fits f g) (a b : Key Z d) :
    slice (concat f g) a b = ∑ p : Duo Z d,
      merge Z d a p * concat (slice f p.1) (slice g p.2) b := by
  rw [slice,h.cut]
  simp only [slice,concat,mulVec,dotProduct,Fintype.sum_prod_type,pairMerge,of_apply,
    Moment.tens,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  simp only [mul_assoc]

theorem read_slice_product (H : Matrix (Key Z d) I ℝ) (h : Fits f g)
    (a : Key Z d) (y : Tape I n) :
    read H (slice (concat f g) a) n y = ∑ p : Duo Z d,
      merge Z d a p * read H (concat (slice f p.1) (slice g p.2)) n y := by
  simp only [read,dotProduct,slice_product h,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem entry_right (H : Matrix (Key Z d) I ℝ) (i : I) (b : Key Z d) :
    (Hᵀ * merge Z d) i (empty Z d,b) = H b i := by
  simp [Matrix.mul_apply,merge_left,mul_ite]

theorem entry_left (H : Matrix (Key Z d) I ℝ) (i : I) (a : Key Z d) :
    (Hᵀ * merge Z d) i (a,empty Z d) = H a i := by
  simp [Matrix.mul_apply,merge_right,mul_ite]

theorem branch_entry (H : Matrix (Key Z d) I ℝ) (i : I)
    (hz : H (empty Z d) i = 0) (a b : Key Z d) :
    (Hᵀ * merge Z d) i (a,b) = (if b = empty Z d then H a i else 0) +
    (if a = empty Z d then H b i else 0) + shared H i (a,b) := by
  rw [shared_entry]
  by_cases ha : a = empty Z d
  · simp [ha,hz,entry_right,present]
  by_cases hb : b = empty Z d
  · simp [hb,hz,entry_left,present]
  simp [ha,hb,present]

theorem read_product_step (H : Matrix (Key Z d) I ℝ) (h : Fits f g)
    (i : I) (hz : H (empty Z d) i = 0) (y : Tape I n) :
    read H (concat f g) (n+1) (Match.cons i y) =
      (∑ a, H a i * read H (concat (slice f a) g) n y) +
      (∑ b, H b i * read H (concat f (slice g b)) n y) +
      ∑ p : Duo Z d, shared H i p * read H (concat (slice f p.1) (slice g p.2)) n y := by
  trans ∑ p : Duo Z d, (Hᵀ * merge Z d) i p *
    read H (concat (slice f p.1) (slice g p.2)) n y
  · rw [read_step]
    simp only [read_slice_product H h,Matrix.mul_apply,transpose_apply,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  simp only [Fintype.sum_prod_type,branch_entry H i hz,add_mul,sum_add_distrib,
    ite_mul,zero_mul]
  simp [slice_empty]

end LogRank.Square
