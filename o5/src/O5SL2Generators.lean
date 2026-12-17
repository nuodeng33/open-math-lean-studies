module

public import O5ActualProjection
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

@[expose] public section

/-! Concrete SL₂ generation for the §5 degree bound. All matrix
identities are over an arbitrary field; no search or instance data. -/
open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups BigOperators
namespace MAIS.O5SL2
noncomputable section
variable {K : Type*} [Field K]

/- Work at matrix entries explicitly rather than depending on coercion
transparency for special-linear products. -/
private theorem sl_mul_apply (u v : SL(2,K)) (i j : Fin 2) :
    (u*v) i j = ∑ k : Fin 2, u i k * v k j := by
  change (((u*v : SL(2,K)) : Matrix (Fin 2) (Fin 2) K) i j) = _
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]

private theorem sl_mk_apply (A : Matrix (Fin 2) (Fin 2) K)
    (h : A.det = 1) (i j : Fin 2) : Matrix.SpecialLinearGroup.mk A h i j = A i j := rfl

def upper (t : K) : SL(2,K) :=
  Matrix.SpecialLinearGroup.mk !![1,t;0,1] (by simp [Matrix.det_fin_two_of])

def lower (t : K) : SL(2,K) :=
  Matrix.SpecialLinearGroup.mk !![1,0;t,1] (by simp [Matrix.det_fin_two_of])

def diagonal (a : K) (ha : a ≠ 0) : SL(2,K) :=
  Matrix.SpecialLinearGroup.mk !![a,0;0,a⁻¹] (by simp [Matrix.det_fin_two_of,ha])

def turn (a : K) (ha : a ≠ 0) : SL(2,K) :=
  Matrix.SpecialLinearGroup.mk !![0,a;-a⁻¹,0] (by simp [Matrix.det_fin_two_of,ha])

theorem upper_add (a b : K) : upper (a+b) = upper a * upper b := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [upper,sl_mk_apply, sl_mul_apply, Fin.sum_univ_two,add_comm]

theorem upper_zero : upper (0:K) = 1 := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [upper, sl_mk_apply]

theorem lower_turn (t : K) : lower t * turn 1 one_ne_zero = turn 1 one_ne_zero * upper (-t) := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [upper, lower, turn,sl_mk_apply, sl_mul_apply, Fin.sum_univ_two]

theorem turn_product (a : K) (ha : a ≠ 0) :
    upper a * lower (-a⁻¹) * upper a = turn a ha := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [upper, lower, turn,sl_mk_apply, sl_mul_apply,
      Fin.sum_univ_two,ha]

theorem diagonal_turn (a : K) (ha : a ≠ 0) :
    diagonal a ha * turn 1 one_ne_zero = turn a ha := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [diagonal, turn, sl_mk_apply, sl_mul_apply, Fin.sum_univ_two]

theorem diagonal_conjugates_upper (a : K) (ha : a ≠ 0) (t : K) :
    diagonal a ha * upper t = upper (a^2*t) * diagonal a ha := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [upper,diagonal, sl_mk_apply, sl_mul_apply, Fin.sum_univ_two]
  field_simp

theorem trivial_on_group_of_upper {M : Type*} [Monoid M]
    (ρ : SL(2,K) →* M) (h : ∀ t, ρ (upper t) = 1) : ∀ g, ρ g = 1 := by
  have Hlow (t : K) : ρ (lower t) = 1 := by
    have HH : lower t = turn 1 one_ne_zero * upper (-t) * (turn 1 one_ne_zero)⁻¹ :=
      (eq_mul_inv_iff_mul_eq.mpr (lower_turn t))
    rw [HH, map_mul, map_mul,h,mul_one, ← map_mul,mul_inv_cancel,map_one]
  have Hw (a : K) (ha : a ≠ 0) : ρ (turn a ha) = 1 := by
    rw [← turn_product, map_mul, map_mul, h, Hlow]
    simp
  have Hd (a : K) (ha : a ≠ 0) : ρ (diagonal a ha) = 1 := by
    have H : diagonal a ha = turn a ha * (turn 1 one_ne_zero)⁻¹ :=
      eq_mul_inv_iff_mul_eq.mpr (diagonal_turn a ha)
    rw [H, map_mul, Hw, one_mul]
    have hz := congrArg ρ (mul_inv_cancel (turn (1:K) one_ne_zero))
    simpa only [map_mul,map_one,Hw,one_mul] using hz
  have Htri (g : SL(2,K)) (hg : g 1 0 = 0) : ρ g = 1 := by
    obtain ⟨a,b,ha,rfl⟩ := fin_two_exists_eq_mk_of_apply_zero_one_eq_zero g hg
    have H :
        Matrix.SpecialLinearGroup.mk !![a,b;0,a⁻¹] (by simp [ha]) = diagonal a ha * upper (b/a) := by
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [upper,diagonal, sl_mk_apply, sl_mul_apply,Fin.sum_univ_two]
      field_simp
    rw [H, map_mul,Hd,h,mul_one]
  have Hgen (g : SL(2,K)) (ha : g 0 0 ≠ 0) : ρ g = 1 := by
    let l := lower (-(g 1 0 / g 0 0))
    have hg : (l*g) 1 0 = 0 := by
      simp [sl_mul_apply, l, lower, sl_mk_apply, Fin.sum_univ_two, neg_mul, div_mul_cancel₀ _ ha]
    simpa only [map_mul,l,Hlow,one_mul] using Htri (l*g) hg
  intro g
  by_cases ha : g 0 0 = 0
  · have hd := g.det_coe
    rw [Matrix.det_fin_two] at hd
    have hc : g 1 0 ≠ 0 := by
      intro h0
      change g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 at hd
      rw [ha,h0,zero_mul,mul_zero,sub_zero] at hd
      exact zero_ne_one hd
    have H : (turn (1:K) one_ne_zero * g) 0 0 ≠ 0 := by
      simpa [turn,sl_mk_apply, sl_mul_apply,Fin.sum_univ_two] using hc
    simpa only [map_mul,Hw,one_mul] using Hgen _ H
  · exact Hgen _ ha

end
end MAIS.O5SL2
#print axioms MAIS.O5SL2.trivial_on_group_of_upper
#print axioms MAIS.O5SL2.diagonal_conjugates_upper
