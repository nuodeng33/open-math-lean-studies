module

public import AQuadric.Multiplicity

/-! A-QUADRIC-INFINITY. Homogenization and the first normal coefficient at each axial point. -/
@[expose] public section
namespace MultiplicationBudget.AQuadric
noncomputable section

namespace Input

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (d : Input 𝕜)

def homogeneous (u w l z : 𝕜) :=
  d.quart u w l + z*d.cubic u w l + z^2*d.quadratic u w l + z^3*d.linear u w l

def projective (u w l z : 𝕜) :=
  2*u*w - d.T*l^2 + d.middle*l*z - d.offset*z^2

lemma homogenizes (u w l z : 𝕜) (hz : z ≠ 0) :
    d.homogeneous u w l z = z^4*d.potential (u/z) (w/z) (l/z) ∧
    d.projective u w l z = z^2*d.constraint (u/z) (w/z) (l/z) := by
  unfold homogeneous potential quart cubic quadratic linear projective constraint conic
  constructor <;> field_simp
  ring

omit [CharZero 𝕜] in
lemma on_boundary (u w l : 𝕜) :
    d.homogeneous u w l 0 = d.quart u w l ∧
    d.projective u w l 0 = 2*u*w - d.T*l^2 := by
  simp [homogeneous,projective]

omit [CharZero 𝕜] in
lemma axis_cubics :
    d.cubic 1 0 0 = d.κ*(3*d.b-d.S 13)/3 ∧ d.cubic 0 1 0 = d.κ/3 := by
  simp [cubic,axis]

lemma axes_transverse (h : d.General) : d.cubic 1 0 0 ≠ 0 ∧ d.cubic 0 1 0 ≠ 0 := by
  rw [d.axis_cubics.1,d.axis_cubics.2]
  exact ⟨div_ne_zero (mul_ne_zero h.k h.axis) (by norm_num),div_ne_zero h.k (by norm_num)⟩

omit [CharZero 𝕜] in
lemma conic_scale (u w l s : 𝕜) :
    d.quart (s*u) (s*w) (s*l) = s^4*d.quart u w l := by
  unfold quart
  ring

end Input

end
end MultiplicationBudget.AQuadric
