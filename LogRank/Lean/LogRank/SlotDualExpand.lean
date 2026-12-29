module

public import LogRank.SlotDualCore

/-! Expansion of the dual trace against the two vector readouts. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotDual

open Finset Matrix
open scoped Kronecker

variable {X Y D I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]

private theorem row_dot (A : Matrix X I ℝ) (H : Matrix I X ℝ) (i : I) (x : X) :
    (H * A) i ⬝ᵥ A x = ∑ u, H i u * (A u ⬝ᵥ A x) := by
  simp only [dotProduct,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [sum_comm]

private theorem change_order (f : X → Y → X → Y → ℝ) :
    (∑ u, ∑ y, ∑ x, ∑ v, f u y x v) = ∑ x, ∑ y, ∑ u, ∑ v, f u y x v := by
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private theorem diagonal_term (A : Matrix X I ℝ) (C : Matrix Y J ℝ)
    (L : Matrix (D × I) X ℝ) (B : Matrix J Y ℝ) (H : Matrix I X ℝ)
    (N : Matrix (D × J) Y ℝ) (F : X → Y → ℝ) (d : D) (i : I) (j : J) :
    ((L ⊗ₖ B) * twist F A C * (fast H N)ᵀ) ((d,i),j) ((d,i),j) =
      ∑ x, ∑ y, F x y * ((L (d,i) x * ((H * A) i ⬝ᵥ A x)) *
        (N (d,j) y * ((B * C) j ⬝ᵥ C y))) := by
  conv_lhs =>
    simp only [Matrix.mul_apply,Finset.sum_mul,Fintype.sum_prod_type,transpose_apply,
      fast,SlotMix.perm,Equiv.coe_fn_mk,submatrix_apply,Equiv.prodComm_apply,
      Prod.swap_prod_mk,kronecker_apply,twist,of_apply]
    rw [change_order]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [row_dot,row_dot]
  simp only [Finset.mul_sum]
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable [Fintype D]

private theorem combine (c : ℝ) (f : D → I → ℝ) (g : D → J → ℝ) :
    (∑ t : (D × I) × J, c * (f t.1.1 t.1.2 * g t.1.1 t.2)) =
      c * ((fun d => ∑ i, f d i) ⬝ᵥ (fun d => ∑ j, g d j)) := by
  simp only [dotProduct,Fintype.sum_prod_type,Finset.sum_mul_sum]
  simp only [Finset.mul_sum]

theorem expand (A : Matrix X I ℝ) (C : Matrix Y J ℝ)
    (L : Matrix (D × I) X ℝ) (B : Matrix J Y ℝ) (H : Matrix I X ℝ)
    (N : Matrix (D × J) Y ℝ) (F : X → Y → ℝ) :
    SlotDual.test A C L B H N F =
      ∑ x, ∑ y, F x y * (SlotDual.read A L H x ⬝ᵥ SlotDual.read C N B y) := by
  let f (x : X) (d : D) (i : I) := L (d,i) x * ((H * A) i ⬝ᵥ A x)
  let g (y : Y) (d : D) (j : J) := N (d,j) y * ((B * C) j ⬝ᵥ C y)
  calc
    _ = ∑ t : (D × I) × J, ∑ x, ∑ y, F x y * (f x t.1.1 t.1.2 * g y t.1.1 t.2) := by
      rw [SlotDual.test,Matrix.trace]
      exact sum_congr rfl fun t _ => diagonal_term A C L B H N F t.1.1 t.1.2 t.2
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      exact sum_congr rfl fun y _ => combine (F x y) (f x) (g y)

end LogRank.SlotDual
