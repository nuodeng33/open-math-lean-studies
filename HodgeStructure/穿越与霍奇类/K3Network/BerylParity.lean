import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.Linarith

namespace KSBeryl
open Finset

def Row (F : Type) [Field F] (a : ℕ) (z : F) : Prop :=
  ∃ (v s : Fin a → F) (σ : Equiv.Perm (Fin a)),
    (∀ i, v i ≠ 0) ∧ (∏ i, s i) = z ∧
    ∀ i, s i * v (σ i) = (-1) * v i

theorem row_product {F : Type} [Field F] {a : ℕ} {z : F} (h : Row F a z) :
    z = (-1)^a := by
  obtain ⟨v,s,σ,hv,hs,he⟩ := h
  have hp : (∏ i, s i * v (σ i)) = (∏ i, (-1 : F) * v i) :=
    prod_congr rfl fun i _ => he i
  rw [prod_mul_distrib, prod_mul_distrib, hs, Equiv.prod_comp σ v, prod_const,
      card_univ, Fintype.card_fin] at hp
  exact mul_right_cancel₀ (prod_ne_zero_iff.mpr fun i _ => hv i) hp

theorem signs {F : Type} [Field F] [CharZero F] {a : ℕ}
    (h : Row F a (-1)) (h' : Row F a 1) : False := by
  have he := (row_product h).trans (row_product h').symm
  have hz : (2 : F) = 0 := by
    rw [← one_add_one_eq_two]
    exact neg_eq_iff_add_eq_zero.mp he
  simp at hz

variable {E : Type} [AddCommGroup E] [Module ℚ E]

def FreeSum (b : Fin 90 → E) : Prop :=
  ∀ c : Fin 90 → ℚ, (∑ i, c i • b i) = 0 → ∀ i j, c i = c j

theorem forbid_equal {b : Fin 90 → E} (h : FreeSum b)
    {d e : ℚ} (hd : 0 < d)
    (he : d • (b 0 + b 1) = e • (b 2 + b 3)) : False := by
  let c : Fin 90 → ℚ := fun i =>
    ((if i = 0 then d else 0) + (if i = 1 then d else 0)) -
    ((if i = 2 then e else 0) + (if i = 3 then e else 0))
  have hc : (∑ i, c i • b i) = 0 := by
    simp only [c, sub_smul, add_smul, sum_add_distrib, sum_sub_distrib]
    simp only [ite_smul, zero_smul, sum_ite_eq', mem_univ, ite_true]
    rw [← smul_add, ← smul_add, sub_eq_zero]
    exact he
  have hz := h c hc 0 4
  have : d = 0 := by simpa [c] using hz
  exact hd.ne' this

def Test (F : Type) [Field F] (a : ℕ) (μ z : E) : Prop :=
  (∃ d : ℚ, 0 < d ∧ d • z = μ) ∨ (Row F a (-1) ∧ Row F a 1)

theorem two_pairs {F : Type} [Field F] [CharZero F]
    {b : Fin 90 → E} (h : FreeSum b)
    {a : ℕ} {μ : E}
    (h₁ : Test F a μ (b 0+b 1))
    (h₂ : Test F a μ (b 2+b 3)) : False := by
  rcases h₁ with ⟨d,hd,h₁⟩ | ⟨x,y⟩
  · rcases h₂ with ⟨e,_,h₂⟩ | ⟨x,y⟩
    · exact forbid_equal h hd (h₁.trans h₂.symm)
    · exact signs x y
  · exact signs x y

end KSBeryl