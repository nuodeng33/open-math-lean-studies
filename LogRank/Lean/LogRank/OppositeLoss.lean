module

public import LogRank.SquareCut
public import LogRank.JointGrowth

/-! The simultaneous growth lower bounds force *small* losses
of the opposite degree-two space under complementary restrictions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Paired

open ProductGrowth Exceptional Relations Matrix

variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {U : Space X} {H : ℕ}

omit [Fintype X] [Fintype Y] in
theorem columns_square (f : X → Y → Bool) : columns f ≤ columns f * columns f := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨y,rfl⟩
  have h : (bitMatrix f).col y ∈ columns f := Submodule.subset_span (Set.mem_range_self _)
  have hh : (bitMatrix f).col y * (bitMatrix f).col y = (bitMatrix f).col y := by
    funext x
    rw [Pi.mul_apply,← pow_two,Matrix.col_apply]
    simp
  exact hh ▸ Submodule.mul_mem_mul h h

theorem inc_mono {A B C : Space X} (h : A ≤ B) : inc B C ≤ inc A C := by
  have h1 := plus A C
  have h2 := plus B C
  have h3 := ProductGrowth.mono (inf_le_inf_left C h)
  rw [inf_comm C,inf_comm C] at h3
  unfold inc
  omega

theorem full_bound (f : X → Y → Bool) :
    2*(dim (columns f * columns f) + dim (columns (Function.swap f) * columns (Function.swap f)))
      ≤ (bitMatrix f).rank * ((bitMatrix f).rank + 3) := by
  have h := square_cut f (le_refl (columns f))
  have hd := (budget_cut f (le_refl (columns f))).1
  rw [dim_columns] at hd
  have hb := dim_mul (cut f (columns f)) (cut f (columns f))
  rw [show dim (cut f (columns f)) = 0 by omega,zero_mul] at hb
  rw [inc,sup_eq_right.mpr (columns_square _),loss,dim_columns] at h
  have he := (ProductGrowth.mono (columns_square f))
  rw [dim_columns] at he
  rw [Nat.mul_add 2,Nat.mul_assoc 2] at h
  rw [Nat.mul_add (bitMatrix f).rank (bitMatrix f).rank 3]
  omega

/-- For every nonzero U covered by Outside the cost on the opposite
side is strictly less than r dim(U)/H, with an additional saving of
binomial(dim(U),2). No independence of the columns is assumed. -/
theorem small_loss
    (h : H*(dim (columns f)*dim U) <
      H*extra (columns f) 1 U + dim (columns f)*dim U)
    (hU : U ≤ columns f) :
    H*(2*loss (columns (Function.swap f)) (cut f U) + dim U*(dim U-1)) <
      2*(bitMatrix f).rank * dim U := by
  have hi : extra (columns f) 1 U ≤ inc (columns f) (columns f * U) := by
    apply inc_mono
    rw [overhead,mul_one]
    exact le_sup_left
  have hb := square_cut f hU
  have hp : 0 < dim U := by
    by_contra! hn
    rw [show dim U = 0 by omega,mul_zero,add_zero] at h
    have hle : extra (columns f) 1 U ≤ 0 := by
      apply hi.trans
      have hx := dim_mul (columns f) U
      rw [show dim U = 0 by omega,mul_zero] at hx
      have he := dim_sup (columns f) (columns f * U)
      unfold inc
      omega
    rw [Nat.eq_zero_of_le_zero hle,mul_zero] at h
    omega
  rw [dim_columns] at h
  have hz : dim U * (dim U-1) + dim U = dim U * dim U := by
    rw [Nat.mul_sub,Nat.mul_one]
    exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hp)
  rw [← hz] at hb
  have he : inc (columns f) (columns f * U) * 2 +
      (2 * loss (columns (Function.swap f)) (cut f U) + dim U * (dim U - 1)) ≤
      2 * (bitMatrix f).rank * dim U := by rw [Nat.mul_assoc] at hb ⊢; omega
  rw [Nat.mul_assoc]
  nlinarith only [h,Nat.mul_le_mul_left H hi,Nat.mul_le_mul_left H he]

end LogRank.Paired
