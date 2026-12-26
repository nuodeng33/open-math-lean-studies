module

public import TensorFrontiers.TR19.Five.Pfaffian
public import Mathlib.Tactic.LinearCombination

/-! A nonzero Pfaffian column spans the entire kernel of a size-five alternating matrix. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition.BinaryMode TensorFrontiers.TR19.Pencil Module
open scoped RealInnerProductSpace Matrix Classical

namespace TensorFrontiers.TR19.Five

theorem four_rows (A : M) (i j k l : Fin 5) (x : V) (hp : pf A i j k l ≠ 0)
    (h : ∀ r, skew A r i * x i + skew A r j * x j + skew A r k * x k +
      skew A r l * x l = 0) : x i = 0 ∧ x j = 0 ∧ x k = 0 ∧ x l = 0 := by
  have hi := h i
  have hj := h j
  have hk := h k
  have hl := h l
  suffices hf : pf A i j k l * x i = 0 ∧ pf A i j k l * x j = 0 ∧
      pf A i j k l * x k = 0 ∧ pf A i j k l * x l = 0 by
    simpa only [mul_eq_zero,hp,false_or] using hf
  unfold pf
  have hc (a : Fin 5) : skew A a a = 0 := by simp [skew]
  rw [hc] at hi hj hk hl
  rw [skew_swap A j i] at hj
  rw [skew_swap A k i,skew_swap A k j] at hk
  rw [skew_swap A l i,skew_swap A l j,skew_swap A l k] at hl
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination -skew A k l * hj + skew A j l * hk - skew A j k * hl
  · linear_combination skew A k l * hi - skew A i l * hk + skew A i k * hl
  · linear_combination -skew A j l * hi + skew A i l * hj - skew A i j * hl
  · linear_combination skew A j k * hi - skew A i k * hj + skew A i j * hk

theorem no_other {A : M} {e : Fin 5} (he : kernel A e ≠ 0) {x : V}
    (hv : x e = 0) (hx : skew A *ᵥ x = 0) : x = 0 := by
  have hp : pf A (e.succAbove 0) (e.succAbove 1) (e.succAbove 2) (e.succAbove 3) ≠ 0 :=
    fun h => he (by rw [kernel,h,mul_zero])
  have h := four_rows A _ _ _ _ x hp (by
    intro r
    have h₁ : (∑ s, skew A r s * x s) = 0 := congrFun hx r
    rw [Fin.sum_univ_succAbove _ e, hv, mul_zero, zero_add, Fin.sum_univ_four] at h₁
    exact h₁)
  funext r
  by_cases hr : r = e
  · exact hr.symm ▸ hv
  obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq hr
  fin_cases a
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  exact h.2.2.2

theorem spanning {A : M} (h : kernel A ≠ 0) {x : V} (hx : skew A *ᵥ x = 0) :
    ∃ a : ℝ, x = a • kernel A := by
  obtain ⟨e,he⟩ := Function.ne_iff.mp h
  change kernel A e ≠ 0 at he
  refine ⟨x e / kernel A e,sub_eq_zero.mp (no_other he ?_ ?_)⟩
  · rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ he,sub_self]
  rw [Matrix.mulVec_sub,Matrix.mulVec_smul,kernel_mul,smul_zero,hx,sub_zero]

end TensorFrontiers.TR19.Five
