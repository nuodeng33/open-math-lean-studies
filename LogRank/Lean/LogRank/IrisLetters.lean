module

public import LogRank.IrisBlock
public import LogRank.IrisBase

/-! The two rotated alphabets use one physical shuffle ring and one common pairing. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Iris

open Finset Matrix Jet Compression Moment Square Square.Fast Brook
open scoped Classical
variable {Z : Type} [Fintype Z] {d k : ℕ} {U V : Op Z d}

def letters (U V : Op Z d) : Key Z d ⊕ Key Z d → R₁ Z d :=
  Sum.elim (letterWord U) (letterWord V)

def product (U V : Op Z d) := block (changeProduct U) (changeProduct V)

theorem product_law (hu : U * Uᵀ = 1) (hv : V * Vᵀ = 1) :
    Law (product U V) :=
  block_law (law_changeProduct hu) (law_changeProduct hv)

theorem product_cost (hu : Uᵀ * U = 1) (hv : Vᵀ * V = 1) :
    Cost (product U V) 16 :=
  block_cost (changeProduct_cost hu) (changeProduct_cost hv) (by norm_num)

theorem letters_deep (U V : Op Z d) : Deep (positive₁ Z d) 1 (letters U V) := by
  rintro (i|i)
  · exact letterWord_deep U i
  exact letterWord_deep V i

theorem lin_letterWord (U : Op Z d) (i : Key Z d) :
    lin (letterWord (1 : Op Z d)) (U.col i) = letterWord U i := by
  apply (coeff₁ Z d).injective
  funext x
  simp only [lin,map_sum,map_smul,coeff₁_letterWord,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,letter_eq,Matrix.mul_one,col_apply,Matrix.mul_apply]
  exact sum_congr rfl fun j _ => mul_comm _ _

theorem cols_letters (U V : Op Z d) :
    cols (letterWord 1) (fromCols U V) = letters U V := by
  funext i
  cases i with
  | inl i => exact lin_letterWord U i
  | inr i => exact lin_letterWord V i

variable {U₀ U₁ : Op Z (k+k)}

theorem letters_split (hu : U₀ * U₀ᵀ = 1) (hv : U₁ * U₁ᵀ = 1) :
    let x := letters U₀ U₁
    split Z k ∘ x = (left Z k ∘ x) + (right Z k ∘ x) +
      fuse (product U₀ U₁) (left Z k ∘ x) (right Z k ∘ x) := by
  funext i
  cases i with
  | inl i =>
    rw [Pi.add_apply,product,block_inl]
    exact congrFun (split_letterWord_fuse hu) i
  | inr i =>
    rw [Pi.add_apply,product,block_inr]
    exact congrFun (split_letterWord_fuse hv) i

end LogRank.Iris
