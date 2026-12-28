module

public import LogRank.ExchangeCross

/-! Both estimates for the partial transpose of a block Gram matrix. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Exchange

open Finset Matrix Moment Compression
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

/-- The two operator bounds use the very same array with different output indices. -/
structure Bounds (C : J → Matrix I O ℝ) (δ : ℝ) : Prop where
  nn : 0 ≤ δ
  direct : ∀ x, (∑ j, en (C j *ᵥ x)) ≤ en x
  rotated : ∀ y, (∑ j, en ((C j)ᵀ *ᵥ y)) ≤ δ^2 * en y

variable {C : J → Matrix I O ℝ}

def swap (C : J → Matrix I O ℝ) (i j : J) := (C j)ᵀ * C i

omit [Fintype J] [Fintype O] in
theorem swap_symm (C : J → Matrix I O ℝ) (i j : J) :
    (swap C i j)ᵀ = swap C j i := by
  simp only [swap,transpose_mul,transpose_transpose]

theorem Bounds.slice (h : Bounds C δ) : Slice (swap C) δ := by
  intro x
  simp only [swap,← mulVec_mulVec]
  apply (sum_le_sum (s := univ) fun j _ => h.rotated (C j *ᵥ x)).trans
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h.direct x) (sq_nonneg δ)

theorem Bounds.row (h : Bounds C δ) (x : J → I → ℝ) :
    en (∑ j, (C j)ᵀ *ᵥ x j) ≤ ∑ j, en (x j) := by
  let M : Matrix (J × I) O ℝ := Matrix.of fun p => C p.1 p.2
  have hs : Contractive M := by
    intro v
    simpa only [test,M,mulVec,dotProduct,Fintype.sum_prod_type,of_apply,en] using h.direct v
  let y (p : J × I) := x p.1 p.2
  have he : Mᵀ *ᵥ y = ∑ j, (C j)ᵀ *ᵥ x j := by
    funext a
    simp only [M,mulVec,dotProduct,Fintype.sum_prod_type,transpose_apply,of_apply,
      Finset.sum_apply,y]
  rw [← he]
  simpa only [test,y,dotProduct,Fintype.sum_prod_type,en] using hs.trans y

theorem Bounds.contract (h : Bounds C δ) : Contractive (join (swap C)) := by
  intro x
  rw [test,middle,middle x]
  simp only [join_mul,swap,← mulVec_mulVec]
  apply (sum_le_sum (s := univ) fun i _ => h.row (fun j => C i *ᵥ atSlot x j)).trans
  rw [sum_comm]
  exact sum_le_sum fun j _ => h.direct _

end LogRank.Exchange
