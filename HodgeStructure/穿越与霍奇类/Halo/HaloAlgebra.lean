import HaloRing
namespace Sections
open Module Submodule
noncomputable section
variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A]
namespace Mirror

theorem left_scalar (r : k) (x y : Mirror k A) : (r • x)*y = r • (x*y) := by
  apply mirror_ext
  · simp
  · intro t; simp [mul_add]

instance : Algebra k (Mirror k A) := Algebra.ofModule left_scalar
    (fun r x y => by rw [mul_comm,left_scalar,mul_comm])

theorem halves (x : Mirror k A) : upA (piA x)+upD (piD x)=x := by
  apply mirror_ext
  · change piA x + (0:A) = _
    rw [add_zero]
  · intro t
    change ((0:Dual k A)+piD x) t = _
    rw [zero_add]

def pairEquiv : Mirror k A ≃ₗ[k] (A × Dual k A) :=
  LinearEquiv.refl k (A × Dual k A)

instance [FiniteDimensional k A] : FiniteDimensional k (Mirror k A) :=
  FiniteDimensional.of_injective pairEquiv.toLinearMap pairEquiv.injective

@[simp] theorem a_left (x : A) : piA (upA (k:=k) x) = x := rfl
@[simp] theorem a_right (x : A) : piD (upA (k:=k) x) = 0 := rfl
@[simp] theorem d_left (x : Dual k A) : piA (upD x) = 0 := rfl
@[simp] theorem d_right (x : Dual k A) : piD (upD x) = x := rfl

end Mirror
end
end Sections
