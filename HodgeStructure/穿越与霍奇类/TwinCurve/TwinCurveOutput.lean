import TwinCurveInvert

namespace TwinCurve

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem good_double (A : Module.End K V) : Good (doubleMap A) (lift A) :=
  ⟨exchange A, square A⟩

def shift (A : Module.End K V) (t : K) : Module.End K V := A - t • (1 : Module.End K V)

theorem shift_eq (A : Module.End K V) (t : K) (v : V) :
    shift A t v = A v - t • v := rfl

theorem ker_iff (A : Module.End K V) (t : K) (v : V) :
    shift A t v = 0 ↔ A v = t • v := by
  rw [shift_eq, sub_eq_zero]

def joint (X H : Module.End K V) (t y : K) (n : ℕ) : Submodule K V :=
  LinearMap.ker (shift X t ^ n) ⊓ LinearMap.ker (shift H y ^ n)

theorem joint_iff (X H : Module.End K V) (t y : K) (n : ℕ) (v : V) :
    v ∈ joint X H t y n ↔ (shift X t ^ n) v = 0 ∧ (shift H y ^ n) v = 0 := Iff.rfl

end TwinCurve
