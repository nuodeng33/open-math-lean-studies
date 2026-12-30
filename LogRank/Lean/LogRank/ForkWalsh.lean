module

public import LogRank.ForkFrame
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Walsh characters on a binary vector space and the adjoint of a linear map. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fork

open Finset Matrix
open scoped Classical
open LogRank.Spread

variable {n : ℕ}

theorem walsh_binary (n : ℕ) : Binary (Fin n → ZMod 2) := by
  intro x
  funext i
  exact (by decide : ∀ a : ZMod 2, a + a = 0) (x i)

/-- The real sign of the binary dot product. -/
def walshChar (x y : Fin n → ZMod 2) : ℝ :=
  if x ⬝ᵥ y = 0 then 1 else -1

theorem walshChar_mult (x y g : Fin n → ZMod 2) :
    walshChar (x+y) g = walshChar x g * walshChar y g := by
  unfold walshChar
  rw [add_dotProduct]
  have hb : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  rcases hb (x ⬝ᵥ g) with h|h <;> rcases hb (y ⬝ᵥ g) with h'|h' <;>
    rw [h,h'] <;> simp [show (1:ZMod 2)+1=0 by decide]

theorem walshChar_symm (x y : Fin n → ZMod 2) :
    walshChar x y = walshChar y x := by
  rw [walshChar,walshChar,dotProduct_comm]

theorem walshChar_sum (x : Fin n → ZMod 2) :
    (∑ g, walshChar x g) =
      if x = 0 then (Fintype.card (Fin n → ZMod 2) : ℝ) else 0 := by
  by_cases hx : x = 0
  · simp [hx,walshChar]
  rw [ite_eq_right hx]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  let e : Fin n → ZMod 2 := Pi.single i 1
  have he : walshChar x e = -1 := by
    change x i ≠ 0 at hi
    rw [walshChar,show x ⬝ᵥ e = x i from dotProduct_single_one x i,ite_eq_right hi]
  have hs : (∑ g, walshChar x (g+e)) = ∑ g, walshChar x g :=
    Equiv.sum_comp (Equiv.addRight e) (walshChar x)
  have hw (g : Fin n → ZMod 2) : walshChar x (g+e) = -walshChar x g := by
    rw [walshChar_symm,walshChar_mult,walshChar_symm e,he,walshChar_symm g,mul_neg_one]
  simp only [hw,sum_neg_distrib] at hs
  linarith only [hs]

def walsh (n : ℕ) : Frame (Fin n → ZMod 2) where
  char := walshChar
  mult := walshChar_mult
  symm := walshChar_symm
  gram := by
    intro x y
    simp_rw [← walshChar_mult]
    rw [walshChar_sum]
    have hf : x+y=0 ↔ x=y := by rw [flip_eq (walsh_binary n),add_zero]
    by_cases h : x = y
    · rw [ite_eq_left (hf.mpr h),ite_eq_left h]
    rw [ite_eq_right (mt hf.mp h),ite_eq_right h]

private theorem walsh_kernel (P : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) :
    (∑ x, ∑ y, walshChar (P x) y) =
      (Fintype.card (LinearMap.ker P) : ℝ) * Fintype.card (Fin n → ZMod 2) := by
  simp_rw [walshChar_sum]
  have hc : Fintype.card (LinearMap.ker P) = (univ.filter fun x => P x = 0).card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => by simp [LinearMap.mem_ker])
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,hc]

/-- Transposition transfers a linear map across the characters and preserves
the size of its kernel, by summing the same character table in both orders. -/
theorem walsh_adj (n : ℕ) (π₀ : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) :
    ∃ A : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2),
      (∀ x g, (walsh n).char (π₀ x) g = (walsh n).char x (A g)) ∧
      Fintype.card (LinearMap.ker A) = Fintype.card (LinearMap.ker π₀) := by
  let A := (LinearMap.toMatrix' π₀)ᵀ.mulVecLin
  have he (x g : Fin n → ZMod 2) : walshChar (π₀ x) g = walshChar x (A g) := by
    simp only [walshChar,A,mulVecLin_apply,dotProduct_transpose_mulVec,
      LinearMap.toMatrix'_mulVec,dotProduct_comm (π₀ x) g]
  refine ⟨A,he,?_⟩
  have hs (x g : Fin n → ZMod 2) : walshChar (π₀ x) g = walshChar (A g) x :=
    (he x g).trans (walshChar_symm _ _)
  have h : (Fintype.card (LinearMap.ker A) : ℝ) * Fintype.card (Fin n → ZMod 2) =
      (Fintype.card (LinearMap.ker π₀) : ℝ) * Fintype.card (Fin n → ZMod 2) := by
    rw [← walsh_kernel A,← walsh_kernel π₀,sum_comm]
    simp only [hs]
  have hne : (Fintype.card (Fin n → ZMod 2) : ℝ) ≠ 0 := by positivity
  exact Nat.cast_injective (mul_right_cancel₀ hne h)

end LogRank.Fork
