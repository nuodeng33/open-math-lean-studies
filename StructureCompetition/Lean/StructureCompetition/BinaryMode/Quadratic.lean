module

public import StructureCompetition.BinaryMode.Contacts

/-! Cauchy inequality and removal of one saturated direction for product deficits. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {m n : ℕ}

def ProductBound (T : Tensor m n) (c : ℝ) : Prop :=
  ∀ x y, ‖T (x ⊗ₜ[ℝ] y)‖^2 ≤ c*‖x‖^2*‖y‖^2

theorem spectral_product_bound (T : Tensor m n) : ProductBound T ((spectral T)^2) :=
  slice_bound T

theorem discriminant_bound {a b c : ℝ} (ha : 0≤a)
    (h : ∀ t : ℝ, 0≤ c+2*t*b+t^2*a) : b^2≤a*c := by
  rcases ha.eq_or_lt with hz|hp
  · subst a
    by_cases hb : b=0
    · simp [hb]
    have ht := h ((-c-1)/(2*b))
    have hd : 2*((-c-1)/(2*b))*b = -c-1 := by field_simp
    rw [hd,mul_zero] at ht
    linarith
  have ht := h (-b/a)
  field_simp at ht
  linarith only [ht]

theorem deficit_cauchy {T : Tensor m n} {c : ℝ} (h : ProductBound T c)
    (x : Vec 2) (v y : Vec n) :
    (c*‖x‖^2*⟪v,y⟫ - ⟪pencil T x v,pencil T x y⟫)^2 ≤
      (c*‖x‖^2*‖v‖^2-‖pencil T x v‖^2)*(c*‖x‖^2*‖y‖^2-‖pencil T x y‖^2) := by
  apply discriminant_bound (sub_nonneg.mpr (h x v))
  intro t
  have ht : ‖pencil T x (t • v+y)‖^2 ≤ c*‖x‖^2*‖t • v+y‖^2 := h x _
  rw [map_add,map_smul,norm_add_sq_real,norm_add_sq_real,real_inner_smul_left,
    real_inner_smul_left,norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,sq_abs] at ht
  simp only [pencil_apply] at ht ⊢
  linarith only [ht]

theorem remove_saturated {T : Tensor m n} {c : ℝ} (h : ProductBound T c)
    (x : Vec 2) {v : Vec n} (hv : ‖v‖=1)
    (sat : ‖pencil T x v‖^2=c*‖x‖^2) (y : Vec n) (t : ℝ) :
    c*‖x‖^2*‖y-t • v‖^2 - ‖pencil T x (y-t • v)‖^2 =
      c*‖x‖^2*‖y‖^2-‖pencil T x y‖^2 := by
  have eq := saturated_inner (A := pencil T x) (c := c*‖x‖^2) (h x) (x := v)
    (by rw [sat,hv,one_pow,mul_one]) y
  rw [map_sub,map_smul,norm_sub_sq_real,norm_sub_sq_real,real_inner_smul_right,
    real_inner_smul_right,norm_smul,norm_smul,mul_pow,mul_pow,hv,sat,
    real_inner_comm v y,real_inner_comm (pencil T x v) (pencil T x y),eq]
  ring

end
end StructureCompetition.BinaryMode
