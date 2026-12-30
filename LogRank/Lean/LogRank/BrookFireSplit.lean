module

public import LogRank.BrookFireTerm

/-! Split the two distinguished indices into three pieces, with one large reversed rectangle. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
namespace Fire

variable {I : Type} [Fintype I] {d h n : ℕ}

def above (A : ℝ) (g a : I → ℝ) (i : I) := if g i < 1/(1024*A) then 0 else a i

def below (A : ℝ) (g a : I → ℝ) (i : I) := if g i < 1/(1024*A) then a i else 0

def heavy (d : ℕ) (b c : I → ℝ) (i : I) := if b i * d > 1 then c i else 0

def light (d : ℕ) (b c : I → ℝ) (i : I) := if b i * d > 1 then 0 else c i

def active (A : ℝ) (g : I → ℝ) := univ.filter fun i => 1/(1024*A) ≤ g i

theorem above_support (A : ℝ) (g a : I → ℝ) (i : I) (hi : i ∉ active A g) :
    above A g a i = 0 := by
  simp only [active,mem_filter,mem_univ,true_and,not_le] at hi
  exact ite_eq_left hi

theorem split_branch (B : BranchMap I h) (d : ℕ) (A : ℝ) (g b τ a c : I → ℝ) :
    branch B τ a c =
      branch B τ (above A g a) c +
      branch B τ (below A g a) (light d b c) +
      branch B τ (below A g a) (heavy d b c) := by
  ext o p
  rcases p with ⟨i,x⟩
  simp only [Matrix.add_apply,branch_apply,above,below,heavy,light]
  split_ifs <;> simp

theorem contractWord_add (A B : BranchMap I h) (H : I → FieldOf I) :
    contractWord (A+B) H = contractWord A H + contractWord B H := by
  have he (i : I) : applyWord (A+B) H i = applyWord A H i + applyWord B H i := by
    simp only [applyWord,Matrix.add_apply,Complex.ofReal_add,add_smul,sum_add_distrib]
  simp only [contractWord,raiseOne,he,mul_add,sum_add_distrib]

end Fire
end LogRank.Square.Fast.Brook
