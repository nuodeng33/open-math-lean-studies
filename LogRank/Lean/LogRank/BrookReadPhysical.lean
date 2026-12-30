module

public import LogRank.BrookRead
public import LogRank.BrookSplitPair
public import LogRank.BrookSplitFuse

/-! The tensor readings on the physical word algebra agree with the original slot tests. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Jet Compression
open scoped Classical

variable {Z I : Type} [Fintype Z] {d k n : ℕ} {f : Coef Z d}
    {x : I → R₁ Z d}

@[simp] theorem pair₁_one (f : Coef Z d) : pair₁ f 1 = f (empty Z d) := by
  simp [pair₁_apply,dotProduct,Jet.one,mul_ite]

theorem pair₁_vanish (hf : DegreeLE f k) {a : R₁ Z d}
    (ha : a ∈ positive₁ Z d ^ n) (hn : k < n) : pair₁ f a = 0 := by
  rw [pair₁_apply,dotProduct]
  refine sum_eq_zero fun i _ => ?_
  rcases le_or_gt i.val.length k with hi|hi
  · rw [coeff₁_positive_pow ha i (hi.trans_lt hn),mul_zero]
  rw [hf i hi,zero_mul]

theorem tensorRead_pair₁_vanish (hf : DegreeLE f k) (hx : Deep (positive₁ Z d) 1 x)
    (hn : k < n) : tensorRead (pair₁ f) x n = 0 :=
  funext fun p => pair₁_vanish hf (hx.word_prod p) hn

theorem tensorRead_pair₁ (H : Matrix (Key Z d) I ℝ) (f : Coef Z d) (n : ℕ)
    (hx : ∀ i, coeff₁ Z d (x i) = H.col i) :
    tensorRead (pair₁ f) x n = Square.read H f n := by
  funext p
  rw [tensorRead,pair₁_apply,coeff₁_prod,Square.read]
  simp only [hx]

theorem tensorRead_letterWord (U : Op Z d) (f : Coef Z d) (n : ℕ) :
    tensorRead (pair₁ f) (letterWord U) n = Square.read (letter U) f n :=
  tensorRead_pair₁ _ _ _ (coeff₁_letterWord U)

theorem tensorRead_tint_letterWord (U : Op Z d) (W : Key Z d → ℝ) (f : Coef Z d) (n : ℕ) :
    tensorRead (pair₁ f) (tint W (letterWord U)) n =
    Square.read (letter U * diagonal W) f n := by
  apply tensorRead_pair₁
  intro i
  funext a
  simp only [tint,map_smul,Pi.smul_apply,smul_eq_mul,coeff₁_letterWord,
    col_apply,mul_diagonal,mul_comm]

theorem tensorRead_pair₂_split {f : Coef Z (k+k)} (hf : DegreeLE f k)
    (x : I → R₁ Z (k+k)) (n : ℕ) :
    tensorRead (pair₂ f) (split Z k ∘ x) n =
      tensorRead (pair₁ (concat f f)) x n := by
  funext p
  simp only [tensorRead,Function.comp_apply,← map_prod,pair₂_split hf]

theorem tensorRead_pair₂_left_right {f : Coef Z (k+k)} (hf : DegreeLE f k)
    (x y : I → R₁ Z (k+k)) (n : ℕ) :
    tensorRead (pair₂ f) (fun i => left Z k (x i) * right Z k (y i)) n =
    tensorRead (pair₁ f) x n * tensorRead (pair₁ f) y n := by
  funext p
  simp only [Pi.mul_apply,tensorRead,prod_mul_distrib,← map_prod,pair₂_left_mul_right hf]

end LogRank.Square.Fast.Brook
