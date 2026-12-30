import KSFullIdempotents

namespace KSTower.Corners
open Finset
variable {ι R : Type*} [Ring R] {D : Pair R} {C : Corners D ι}
variable {A B : Matrix ι ι R}

theorem plus (ha : C.supported A) (hb : C.supported B) : C.supported (A+B) := by
  unfold supported at *
  rw [map_add,ha,hb]

theorem minus (ha : C.supported A) (hb : C.supported B) : C.supported (A-B) := by
  unfold supported at *
  rw [map_sub,ha,hb]

theorem offDiagonal (ha : C.supported A) (hb : C.supported B)
    (i j k l : ι) (h : j ≠ k) : A i j * B k l = 0 := by
  rw [←C.right ha i j,←C.left hb k l,mul_assoc,
    ←mul_assoc (C.p j),C.orth j k h,zero_mul,mul_zero]

variable [Fintype ι]

theorem times (ha : C.supported A) (hb : C.supported B) : C.supported (A*B) := by
  unfold supported
  ext i j
  rw [atCut,Matrix.mul_apply,sum_mul,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_assoc,C.right hb k j,←mul_assoc,C.left ha i k]

def assemble (A : Matrix ι ι R) := ∑ i, ∑ j, A i j

theorem actualProduct (ha : C.supported A) (hb : C.supported B) :
    assemble A * assemble B = assemble (A*B) := by
  simp only [assemble,Matrix.mul_apply,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum,sum_eq_single j]
  · rw [mul_sum]
  · intro k _ h
    rw [mul_sum]
    exact sum_eq_zero fun l _ => offDiagonal ha hb i j k l (Ne.symm h)
  · simp

theorem actualComponent (ha : C.supported A) (i j : ι) :
    C.p i * (assemble A * C.p j) = A i j := by
  simp only [assemble,sum_mul,mul_sum]
  rw [sum_eq_single i]
  · rw [sum_eq_single j]
    · rw [C.right ha i j,C.left ha i j]
    · intro l _ h
      rw [←C.right ha i l,mul_assoc,C.orth _ _ h,mul_zero,mul_zero]
    · simp
  · intro k _ h
    refine sum_eq_zero fun l _ => ?_
    rw [←C.left ha k l,←mul_assoc,←mul_assoc,C.orth i k (Ne.symm h),zero_mul,zero_mul]
  · simp

variable [DecidableEq ι]

theorem take_d (ha : C.supported A)
    (h : A ∈ (D.blocks ι).zero ∨ A ∈ (D.blocks ι).one) :
    C.supported ((D.blocks ι).d A) := by
  unfold supported at *
  rw [←C.cut_d h,ha]

theorem take_delta (ha : C.supported A)
    (h : A ∈ (D.blocks ι).zero ∨ A ∈ (D.blocks ι).one) :
    C.supported ((D.blocks ι).δ A) := by
  unfold supported at *
  rw [←C.cut_delta h,ha]

theorem curvature (ha : C.supported A) (h : A ∈ (D.blocks ι).one) :
    C.supported ((D.blocks ι).curvature A) :=
  plus (take_d ha (Or.inr h)) (times ha ha)

theorem flat (ha : C.supported A) (h : (D.blocks ι).curvature A = 0) :
    D.d (assemble A) + assemble A * assemble A = 0 := by
  rw [actualProduct ha ha]
  have u := congrArg assemble h
  simp only [Pair.curvature,assemble,Matrix.add_apply,Pair.block_d,
    Matrix.zero_apply,sum_const_zero,sum_add_distrib] at u
  simp only [assemble,map_sum]
  exact u

end KSTower.Corners
