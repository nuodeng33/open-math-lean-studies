module

public import LogRank.ColumnCostCriterion

/-! Elementary real vectors for an exact amplification of differences. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockTilt

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real
variable {s t l α β ρ γ : ℝ}

variable [Fintype I]

def cell (c : ℝ) (u : I → ℝ) : Unit ⊕ I → ℝ := Sum.elim (fun _ => c) u

theorem cell_dot (s t : ℝ) (u v : I → ℝ) :
    cell s u ⬝ᵥ cell t v = s*t + u ⬝ᵥ v := by
  simp [cell,dotProduct,Fintype.sum_sum_type]

def tensor (u : I → ℝ) (v : J → ℝ) (p : I × J) := u p.1 * v p.2

theorem mul_dot [Fintype J] (u v : I → ℝ) (s t : J → ℝ) :
    tensor u s ⬝ᵥ tensor v t = (u ⬝ᵥ v) * (s ⬝ᵥ t) := by
  simp only [tensor,dotProduct,Fintype.sum_prod_type,sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem pair_cap (v w : I → ℝ) :
    (v+w) ⬝ᵥ (v+w) ≤ 2*(v ⬝ᵥ v) + 2*(w ⬝ᵥ w) := by
  have h := Angle.nn (v-w)
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub] at h
  rw [add_dotProduct,dotProduct_add,dotProduct_add]
  linarith only [h]

theorem orthogonal (v w : I → ℝ) (h : v ⬝ᵥ w = 0) :
    (v+w) ⬝ᵥ (v+w) = v ⬝ᵥ v + w ⬝ᵥ w := by
  rw [add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm w v,h,zero_add,add_zero]

theorem sq_smul (a : ℝ) (v : I → ℝ) :
    (a • v) ⬝ᵥ (a • v) = a^2*(v ⬝ᵥ v) := by
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,sq]

end LogRank.BlockTilt
