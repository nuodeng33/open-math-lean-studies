module

public import LogRank.FastInvFactor

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {I : Type} [Fintype I] {a b : ℝ}

omit [Fintype I] in
def aside (Q : Matrix I I ℝ) : Matrix (Option I) I ℝ :=
  Matrix.of fun i j => match i with
    | none => 0
    | some l => Q l j

omit [Fintype I] in
def doubleInput (P Q : Matrix I I ℝ) (a b : ℝ) :
    Matrix (Option I ⊕ I) (Option I ⊕ I) ℝ :=
  Matrix.fromBlocks (a • block P) (b • aside Q) 0 0

theorem input_none (P Q : Matrix I I ℝ) (a b : ℝ) (g : Option I → ℂ) (v : I → ℂ) :
    applyC (doubleInput P Q a b) (Sum.elim g v) (.inl none) = (a:ℂ) * g none := by
  simp [applyC,doubleInput,Fintype.sum_sum_type,Fintype.sum_option,aside,block]

theorem input_linear (P Q : Matrix I I ℝ) (a b : ℝ) (g : Option I → ℂ) (v : I → ℂ) (i : I) :
    applyC (doubleInput P Q a b) (Sum.elim g v) (.inl (some i)) =
      (a:ℂ) * applyC P (light g) i + (b:ℂ) * applyC Q v i := by
  simp [applyC,doubleInput,Fintype.sum_sum_type,Fintype.sum_option,aside,block,
    light,mul_assoc,mul_sum]

theorem input_first (P Q : Matrix I I ℝ) (a b : ℝ) (v : Option I ⊕ I → ℝ) :
    ((doubleInput P Q a b)ᵀ *ᵥ v) (.inl none) = a * v (.inl none) := by
  simp [mulVec,dotProduct,doubleInput,Fintype.sum_sum_type,Fintype.sum_option,block]

theorem input_middle (P Q : Matrix I I ℝ) (a b : ℝ) (v : Option I ⊕ I → ℝ) (i : I) :
    ((doubleInput P Q a b)ᵀ *ᵥ v) (.inl (some i)) =
      a * (Pᵀ *ᵥ fun j => v (.inl (some j))) i := by
  simp [mulVec,dotProduct,doubleInput,Fintype.sum_sum_type,Fintype.sum_option,block,
    mul_assoc,mul_sum]

theorem input_last (P Q : Matrix I I ℝ) (a b : ℝ) (v : Option I ⊕ I → ℝ) (i : I) :
    ((doubleInput P Q a b)ᵀ *ᵥ v) (.inr i) =
      b * (Qᵀ *ᵥ fun j => v (.inl (some j))) i := by
  simp [mulVec,dotProduct,doubleInput,Fintype.sum_sum_type,Fintype.sum_option,aside,
    mul_assoc,mul_sum]

theorem double_short (P Q : Matrix I I ℝ) (ha : a^2 ≤ 1)
    (hpq : ∀ x, a^2 * Moment.test Pᵀ x + b^2 * Moment.test Qᵀ x ≤ x ⬝ᵥ x) :
    Moment.Contractive (doubleInput P Q a b) := by
  suffices he : Moment.Contractive (doubleInput P Q a b)ᵀ by
    simpa only [transpose_transpose] using he.trans
  intro v
  let w := fun i => v (.inl (some i))
  have h₁ : (a * v (.inl none)) * (a * v (.inl none)) ≤ v (.inl none) * v (.inl none) := by
    rw [← sq,mul_pow,← sq]
    exact mul_le_of_le_one_left (sq_nonneg _) ha
  have h₂ : 0 ≤ ∑ i, v (.inr i) * v (.inr i) :=
    sum_nonneg fun _ _ => mul_self_nonneg _
  simp only [Moment.test,dotProduct,Fintype.sum_sum_type,Fintype.sum_option,
    input_first,input_middle,input_last]
  rw [add_assoc]
  refine le_trans (add_le_add h₁ ?_) (le_add_of_nonneg_right h₂)
  suffices h : (∑ i, a * (Pᵀ *ᵥ w) i * (a * (Pᵀ *ᵥ w) i)) +
      (∑ i, b * (Qᵀ *ᵥ w) i * (b * (Qᵀ *ᵥ w) i)) ≤ w ⬝ᵥ w from h
  apply le_trans _ (hpq w)
  simp only [Moment.test,dotProduct,mul_sum]
  exact le_of_eq (congrArg₂ (· + ·) (sum_congr rfl fun _ _ => by ring)
    (sum_congr rfl fun _ _ => by ring))

end LogRank.Square.Fast.Arc
