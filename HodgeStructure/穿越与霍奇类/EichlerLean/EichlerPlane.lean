import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Module.Prod

/-! A transvection on a split-off hyperbolic plane, over any commutative ring. -/

namespace EichlerPlane
noncomputable section

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

abbrev Space (R M : Type*) := M × R × R

def form (Q : M → R) (x : Space R M) : R := Q x.1 + x.2.1*x.2.2

def shift (B : M →ₗ[R] M →ₗ[R] R) (w : M) (c : R) (x : Space R M) : Space R M :=
  (x.1 + x.2.2 • w, x.2.1 - B x.1 w - x.2.2*c, x.2.2)

def linear (B : M →ₗ[R] M →ₗ[R] R) (w : M) (c : R) :
    Space R M →ₗ[R] Space R M where
  toFun := shift B w c
  map_add' x y := by
    apply Prod.ext
    · simp [shift,add_smul,add_add_add_comm]
    · apply Prod.ext
      · simp [shift];ring
      · rfl
  map_smul' r x := by
    apply Prod.ext
    · simp [shift,smul_add,mul_smul]
    · apply Prod.ext
      · simp [shift];ring
      · rfl

def Polar (Q : M → R) (B : M →ₗ[R] M →ₗ[R] R) : Prop :=
  (∀ w, B w w = Q w + Q w) ∧
  ∀ x w b, Q (x+b • w) = Q x + b*B x w + b*b*Q w

theorem preserve {B : M →ₗ[R] M →ₗ[R] R} {Q : M → R} (h : Polar Q B)
    (w : M) (x : Space R M) : form Q (shift B w (Q w) x) = form Q x := by
  simp only [form,shift,h.2]
  ring

theorem inverse (B : M →ₗ[R] M →ₗ[R] R) (w : M) (c : R) (h : B w w = c+c)
    (x : Space R M) : shift B (-w) c (shift B w c x) = x := by
  apply Prod.ext
  · simp [shift]
  · apply Prod.ext
    · simp [shift,h];ring
    · rfl

def iso {B : M →ₗ[R] M →ₗ[R] R} {Q : M → R} (h : Polar Q B)
    (w : M) : Space R M ≃ₗ[R] Space R M :=
  { linear B w (Q w) with
    invFun := shift B (-w) (Q w)
    left_inv := inverse B w (Q w) (h.1 w)
    right_inv := by
      intro x
      have hw : B (-w) (-w) = Q w + Q w := by simp [h.1 w]
      have he := inverse B (-w) (Q w) hw x
      rw [neg_neg] at he
      exact he }

theorem isometry {B : M →ₗ[R] M →ₗ[R] R} {Q : M → R} (h : Polar Q B)
    (w : M) (x : Space R M) : form Q (iso h w x) = form Q x :=
  preserve h w x

end
end EichlerPlane
