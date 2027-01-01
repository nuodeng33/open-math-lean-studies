import FixedCurveOpposite

namespace FixedCurve

variable {A S V B Q : Type*} [AddCommGroup A] [Module ℚ A]
  [AddCommGroup S] [Module ℚ S] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup B] [Module ℚ B] [AddCommGroup Q] [Module ℚ Q]

structure Transfer (p : V →ₗ[ℚ] V) (B Q : Type*) [AddCommGroup B] [Module ℚ B]
    [AddCommGroup Q] [Module ℚ Q] where
  lift : V →ₗ[ℚ] B
  back : B →ₗ[ℚ] V
  down : B →ₗ[ℚ] Q
  up : Q →ₗ[ℚ] B
  inv : B →ₗ[ℚ] B
  section_eq : ∀ x, back (lift x) = x
  commutes : ∀ x, inv (lift x) = lift (p x)
  cover : ∀ y, up (down y) = y + inv y

variable {p : V →ₗ[ℚ] V} (T : Transfer p B Q)

def toBase := (2 : ℚ)⁻¹ • (T.down.comp T.lift)

def fromBase := T.back.comp T.up

theorem retraces {x : V} (hx : p x = x) : fromBase T (toBase T x) = x := by
  simp only [fromBase,toBase,LinearMap.comp_apply,LinearMap.smul_apply,map_smul,
    T.cover,T.commutes,hx,map_add,T.section_eq]
  module

end FixedCurve
