import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Basis.VectorSpace

noncomputable section

open TensorProduct

namespace QuadricRead

variable {k U V T A B : Type*} [Field k]
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup T] [AddCommGroup A] [AddCommGroup B]
    [Module k U] [Module k V] [Module k T] [Module k A] [Module k B]

def coeff (φ : T →ₗ[k] k) (V : Type*) [AddCommGroup V] [Module k V] :
    V ⊗[k] T →ₗ[k] V :=
  TensorProduct.lift
    { toFun := fun x => φ.smulRight x
      map_add' := by intro x y; ext; simp [smul_add]
      map_smul' := by intro t x; ext y; exact smul_comm (φ y) t x }

theorem coeff_pure (l : T →ₗ[k] k) (x : V) (t : T) :
    coeff l V (x ⊗ₜ[k] t) = l t • x := by
  simp [coeff]

theorem coeff_lift (l : T →ₗ[k] k) (D : U →ₗ[k] V)
    (ρ : B →ₗ[k] T) (z : U ⊗[k] B) :
    coeff l V (TensorProduct.map D ρ z) = D (coeff (l.comp ρ) U z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp only [map_tmul,coeff_pure,LinearMap.comp_apply,map_smul]
  | add x y hx hy => simp only [map_add,hx,hy]

theorem coeff_boundary (l : T →ₗ[k] k) (δ : A →ₗ[k] T)
    (h : ∀ x, l (δ x) = 0) (z : V ⊗[k] A) :
    coeff l V (TensorProduct.map LinearMap.id δ z) = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [coeff_pure,h]
  | add x y hx hy => simp only [map_add,hx,hy,add_zero]

theorem coeff_value (l : T →ₗ[k] k) (D : U →ₗ[k] V)
    (ρ : B →ₗ[k] T) (δ : A →ₗ[k] T) (h : ∀ x, l (δ x) = 0)
    (z : U ⊗[k] B) (b : V ⊗[k] A) :
    coeff l V (TensorProduct.map D ρ z + TensorProduct.map LinearMap.id δ b) ∈
      D.range := by
  rw [map_add,coeff_lift,coeff_boundary l δ h,add_zero]
  exact ⟨_,rfl⟩

end QuadricRead
