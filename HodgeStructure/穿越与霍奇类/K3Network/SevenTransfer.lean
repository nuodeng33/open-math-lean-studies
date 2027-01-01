import SevenMoment
import SevenBase

namespace KSSeven

variable {R : Type} [CommRing R]

def over (R : Type) [CommRing R] : Mat →+* Matrix J J R :=
  (Int.castRingHom R).mapMatrix

theorem lift_trace (R : Type) [CommRing R] (A : Mat) :
    (over R A).trace = (A.trace : R) :=
  (AddMonoidHom.map_trace (Int.castRingHom R) A).symm

theorem lift_moment (R : Type) [CommRing R] (i : ℕ) :
    (over R D * (over R T)^i).trace = if i = 1 then -1 else 0 := by
  rw [← map_pow,← map_mul,lift_trace,moment]
  split <;> simp

theorem lift_invariant (R : Type) [CommRing R] : keeps (over R T) := by
  intro i j hi hj
  change (T i j : R) = 0
  rw [invariant i j hi hj, Int.cast_zero]

theorem lift_tangent (R : Type) [CommRing R] :
    crosses (over R D * over R T - over R T * over R D) := by
  rw [← map_mul,← map_mul,← map_sub]
  intro i j h
  change (((D*T - T*D) i j : ℤ) : R) = 0
  rw [tangent i j h, Int.cast_zero]

theorem not_graded [Nontrivial R] (C : Matrix J J R)
    (hc : keeps C) : C*over R T - over R T*C ≠ over R T := by
  intro he
  have h := graded_zero (lift_tangent R) (lift_invariant R) hc he 0
  rw [lift_moment] at h
  simp at h

theorem lift_nil (R : Type) [CommRing R] : (over R T)^7 = 0 := by
  rw [← map_pow, power7, map_zero]

end KSSeven