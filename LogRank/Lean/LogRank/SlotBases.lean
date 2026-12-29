module

public import LogRank.SpreadWords
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Two disjoint lists of real mutually unbiased bases, from binary fields.
The public coordinate and label sets are ordinary finite ordinals. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.SlotBases
open Finset Matrix

abbrev D (s : ℕ) := Fin (2 ^ (2 * (s + 1)))
abbrev T (s : ℕ) := Fin (2 ^ s)

theorem card_D (s : ℕ) : Fintype.card (D s) = 2 ^ (2 * (s + 1)) := Fintype.card_fin _
theorem card_T (s : ℕ) : Fintype.card (T s) = 2 ^ s := Fintype.card_fin _

namespace Construction
open scoped Classical

abbrev F (s : ℕ) := GaloisField 2 (s + 1)
local instance (s : ℕ) : Fintype (F s) := Fintype.ofFinite _

theorem card_F (s : ℕ) : Fintype.card (F s) = 2 ^ (s + 1) := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 (s + 1) (Nat.succ_ne_zero _)

def label (s : ℕ) : Bool × T s ≃ F s :=
  Fintype.equivOfCardEq (by rw [Fintype.card_prod,Fintype.card_bool,card_T,card_F,pow_succ,mul_comm])

def coords (s : ℕ) : D s ≃ F s × F s :=
  Fintype.equivOfCardEq (by rw [card_D,Fintype.card_prod,card_F,Nat.mul_comm 2,pow_mul,sq])

def functional (s : ℕ) : Module.Dual (ZMod 2) (F s) :=
  (Module.Projective.exists_dual_eq_one (ZMod 2) (one_ne_zero : (1 : F s) ≠ 0)).choose

def chi {s : ℕ} (x : F s) : ℝ := Spread.sgn (functional s x)

variable {s : ℕ}

private theorem chi_zero : chi (0 : F s) = 1 := by simp [chi,Spread.sgn]

private theorem chi_one : chi (1 : F s) = -1 := by
  have h : functional s 1 = 1 :=
    (Module.Projective.exists_dual_eq_one (ZMod 2) (one_ne_zero : (1 : F s) ≠ 0)).choose_spec
  simp [chi,h,Spread.sgn]

private theorem chi_sq (x : F s) : chi x * chi x = 1 := Spread.sgn_sq _

private theorem chi_add (x y : F s) : chi (x + y) = chi x * chi y := by
  rw [chi, map_add, Spread.sgn_add]
  rfl

private theorem chi_sub (x y : F s) : chi (x - y) = chi x * chi y := by
  have h := chi_add (x - y) y
  rw [sub_add_cancel] at h
  rw [h, mul_assoc, chi_sq, mul_one]

private theorem chi_sum (u : F s) :
    ∑ y, chi (u * y) = if u = 0 then (Fintype.card (F s) : ℝ) else 0 := by
  by_cases h : u = 0
  · subst u
    simp [chi_zero]
  rw [ite_eq_right h]
  have he : (∑ y, chi (u * (y + u⁻¹))) = ∑ y, chi (u * y) :=
    Equiv.sum_comp (Equiv.addRight u⁻¹) (fun y => chi (u * y))
  simp_rw [mul_add,mul_inv_cancel₀ h,chi_add,chi_one,← sum_mul] at he
  linarith

def kernel (u k l : F s) : ℝ :=
  ∑ x, chi (k * x) * ∑ y, chi ((u*x+l) * y)

private theorem kernel_zero (k l : F s) :
    kernel 0 k l = if k = 0 ∧ l = 0 then (Fintype.card (F s) : ℝ)^2 else 0 := by
  unfold kernel
  simp only [zero_mul,zero_add,← sum_mul,chi_sum]
  by_cases hk : k = 0 <;> by_cases hl : l = 0 <;> simp [hk,hl,sq]

private theorem kernel_sq (u k l : F s) (h : u ≠ 0) :
    kernel u k l ^ 2 = (Fintype.card (F s) : ℝ)^2 := by
  have hz (x : F s) : u*x+l = 0 ↔ x = -l/u := by
    rw [eq_div_iff h,mul_comm x,eq_neg_iff_add_eq_zero]
  unfold kernel
  simp_rw [chi_sum,hz]
  rw [sum_eq_single_of_mem (-l/u) (mem_univ _)]
  · rw [ite_eq_left rfl,mul_pow,sq (chi _),chi_sq,one_mul]
  intro x _ hx
  rw [ite_eq_right hx,mul_zero]

def row (u : F s) (i z : F s × F s) : ℝ :=
  chi (u*z.1*z.2+i.1*z.1+i.2*z.2) / Fintype.card (F s)

private theorem row_dot (u v : F s) (i j : F s × F s) :
    row u i ⬝ᵥ row v j =
      kernel (u-v) (i.1-j.1) (i.2-j.2) / (Fintype.card (F s) : ℝ)^2 := by
  rw [dotProduct,Fintype.sum_prod_type]
  simp only [row,div_mul_div_comm,← chi_sub,← sum_div,← sq]
  unfold kernel
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← chi_add]
  congr 1
  ring

def basis (s : ℕ) (u : F s) (i z : D s) : ℝ :=
  row u (coords s i) (coords s z)

private theorem basis_dot (u v : F s) (i j : D s) :
    basis s u i ⬝ᵥ basis s v j =
      row u (coords s i) ⬝ᵥ row v (coords s j) :=
  Equiv.sum_comp (coords s) (fun z => row u (coords s i) z * row v (coords s j) z)

theorem orthogonal (u : F s) (i j : D s) :
    basis s u i ⬝ᵥ basis s u j = if i = j then 1 else 0 := by
  rw [basis_dot,row_dot,sub_self,kernel_zero,sub_eq_zero,sub_eq_zero]
  simp only [← Prod.ext_iff,(coords s).injective.eq_iff]
  split
  · exact div_self (by positivity)
  exact zero_div _

theorem unbiased (u v : F s) (i j : D s) (h : u ≠ v) :
    (basis s u i ⬝ᵥ basis s v j)^2 = 1 / (Fintype.card (D s) : ℝ) := by
  rw [basis_dot,row_dot,div_pow,kernel_sq _ _ _ (sub_ne_zero.mpr h),
    Fintype.card_congr (coords s),Fintype.card_prod,Nat.cast_mul,← sq]
  field_simp

end Construction
open Construction

def a (s : ℕ) (p : T s) : D s → D s → ℝ := basis s (label s (false,p))
def b (s : ℕ) (p : T s) : D s → D s → ℝ := basis s (label s (true,p))

theorem a_orthogonal (s : ℕ) (p : T s) (i j : D s) :
    a s p i ⬝ᵥ a s p j = if i = j then 1 else 0 :=
  orthogonal (label s (false,p)) i j

theorem b_orthogonal (s : ℕ) (p : T s) (i j : D s) :
    b s p i ⬝ᵥ b s p j = if i = j then 1 else 0 :=
  orthogonal (label s (true,p)) i j

theorem a_unbiased (s : ℕ) (p q : T s) (i j : D s) (hpq : p ≠ q) :
    (a s p i ⬝ᵥ a s q j)^2 = 1 / (Fintype.card (D s) : ℝ) :=
  unbiased (label s (false,p)) (label s (false,q)) i j ((label s).injective.ne (by simp [hpq]))

theorem b_unbiased (s : ℕ) (p q : T s) (i j : D s) (hpq : p ≠ q) :
    (b s p i ⬝ᵥ b s q j)^2 = 1 / (Fintype.card (D s) : ℝ) :=
  unbiased (label s (true,p)) (label s (true,q)) i j ((label s).injective.ne (by simp [hpq]))

theorem cross_unbiased (s : ℕ) (p q : T s) (i j : D s) :
    (a s p i ⬝ᵥ b s q j)^2 = 1 / (Fintype.card (D s) : ℝ) :=
  unbiased (label s (false,p)) (label s (true,q)) i j ((label s).injective.ne (by simp))

end LogRank.SlotBases
