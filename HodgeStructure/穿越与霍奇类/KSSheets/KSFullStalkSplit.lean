import KSFullStalkReverse

namespace KSStalk
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSLocal KSKoszul
variable {T : Type} [AddCommGroup T] (L : Reflection T (Fin 2) ℂ) (v : KSLocal.Chart T)

def retract (p i : Bool) (x : KSDeck.FourFibre) : KSDeck.PairFibre :=
  if p then
    if i then cap₂ x * L.θ (-v.d) * L.θ (-v.b)
    else cap₂ x * L.θ (-v.a)
  else
    if i then cap₂ x else cap₂ x * L.θ (-v.w)

theorem leftInverse (p i : Bool) (x : KSDeck.PairFibre) :
    retract L v p i (L.enter v p i x) = x := by
  cases p <;> cases i
  · change cap₂ (outer x (L.θ v.w)) * L.θ (-v.w) = x
    rw [capLeft,Matrix.mul_assoc,L.coherence,mul_one]
  · change cap₂ (outer 1 x)=x
    rw [capLeft,one_mul]
  · change cap₂ (outer 1 (x * L.θ v.a)) * L.θ (-v.a) = x
    rw [capLeft,one_mul,Matrix.mul_assoc,L.coherence,mul_one]
  change cap₂ (outer (x * L.θ v.b) (L.θ v.d)) * L.θ (-v.d) * L.θ (-v.b) = x
  rw [capLeft,Matrix.mul_assoc (x * L.θ v.b),L.coherence,mul_one,
    Matrix.mul_assoc,L.coherence,mul_one]

def extend (p i : Bool) (y : KSDeck.PairFibre) : KSDeck.FourFibre :=
  if p && i then outer (L.θ (-v.w) * y * L.θ v.a) 1 else outer y 1

theorem rightInverse (p i : Bool) (y : KSDeck.PairFibre) :
    L.leave v p i (extend L v p i y) = y := by
  cases p <;> cases i
  · change cap₂ (outer y 1) = y
    rw [capLeft,mul_one]
  · change cap₃ (outer y 1) = y
    rw [capRight,one_mul]
  · change cap₂ (outer y 1) = y
    rw [capLeft,mul_one]
  change L.θ v.w * cap₃ (outer (L.θ (-v.w) * y * L.θ v.a) 1) * L.θ (-v.a) = y
  rw [capRight,one_mul,←Matrix.mul_assoc,←Matrix.mul_assoc,L.coherence,one_mul,
    Matrix.mul_assoc,L.coherence,mul_one]

end
end KSStalk