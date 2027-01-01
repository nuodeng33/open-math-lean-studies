import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Ring.Parity

noncomputable section
namespace OrderRead

open Module

variable {R W : Type*} [AddCommGroup R] [Module ℚ R] [AddCommGroup W] [Module ℚ W]

structure Rows (a b : R →ₗ[ℚ] W) where
  rot : R →ₗ[ℚ] R
  first (x : R) : a (rot x) = b x
  second (x : R) : b (rot x) = -a x
  separate : ∀ x y, a x = a y → b x = b y → x = y

variable {a b : R →ₗ[ℚ] W}

def fixed (a b : R →ₗ[ℚ] W) : LinearMap.ker b →ₗ[ℚ] W :=
  a.comp (LinearMap.ker b).subtype

theorem fixed_mem (x : W) : x ∈ (fixed a b).range ↔ ∃ y, a y = x ∧ b y = 0 := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y,rfl,y.property⟩
  · rintro ⟨y,e,h⟩
    exact ⟨⟨y,h⟩,e⟩

theorem faithful (r : Rows a b) : Function.Injective (fixed a b) := by
  intro x y h
  apply Subtype.ext
  apply r.separate x y h
  have ex : b x = 0 := x.property
  have ey : b y = 0 := y.property
  exact ex.trans ey.symm

theorem same_columns (r : Rows a b) : a.range = b.range := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨-r.rot x, by rw [map_neg, r.second, neg_neg]⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨r.rot x,r.first x⟩

theorem both [FiniteDimensional ℚ R] (r : Rows a b) :
    finrank ℚ a.range + finrank ℚ (fixed a b).range = finrank ℚ R := by
  rw [same_columns r, LinearMap.finrank_range_of_inj (faithful r)]
  exact b.finrank_range_add_finrank_ker

theorem square (r : Rows a b) :
    r.rot.comp r.rot = (-1 : ℚ) • (LinearMap.id : R →ₗ[ℚ] R) := by
  apply LinearMap.ext
  intro x
  apply r.separate
  · simp only [LinearMap.comp_apply,r.first,r.second,LinearMap.neg_apply,
      LinearMap.id_apply,neg_one_smul,map_neg]
  · simp only [LinearMap.comp_apply,r.first,r.second,LinearMap.neg_apply,
      LinearMap.id_apply,neg_one_smul,map_neg]

theorem paired [FiniteDimensional ℚ R] (r : Rows a b) :
    Even (finrank ℚ R) := by
  have e := congrArg LinearMap.det (square r)
  rw [LinearMap.det_comp,LinearMap.det_smul,LinearMap.det_id,mul_one] at e
  rcases Nat.even_or_odd (finrank ℚ R) with h|h
  · exact h
  · rw [h.neg_one_pow] at e
    have pos : 0 ≤ (-1 : ℚ) := e ▸ mul_self_nonneg (LinearMap.det r.rot)
    exact (not_le.mpr (neg_lt_zero.mpr (zero_lt_one' ℚ)) pos).elim

end OrderRead
