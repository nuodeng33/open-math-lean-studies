import SevenBasis
import SevenTransfer
import SevenThick

namespace KSSeven

variable (R : Type) [CommRing R] [Nontrivial R]

theorem lift_sixth : (over R T)^6 ≠ 0 := by
  rw [← map_pow,power6]
  intro h
  have hh := congrArg (fun M : Matrix J J R => M 13 2) h
  change ((sq6 13 2 : ℤ) : R) = 0 at hh
  have he : sq6 13 2 = 1 := by decide +kernel
  rw [he,Int.cast_one] at hh
  exact one_ne_zero hh

omit [Nontrivial R] in
theorem blocks :
    over R basis * over R reverseBasis = 1 ∧
    over R reverseBasis * over R basis = 1 ∧
    over R T * over R basis = over R basis * over R jordan := by
  rw [← map_mul,← map_mul,← map_mul,← map_mul,left_test,right_test,chain_test,map_one]
  simp

theorem seven :
    ∃ A B : Matrix J J R, keeps A ∧ crosses (B*A - A*B) ∧
      A^6 ≠ 0 ∧ A^7 = 0 ∧
      (∀ m : ℕ, (B*A^m).trace = if m=1 then -1 else 0) ∧
      (∀ C : Matrix J J R, keeps C → C*A - A*C ≠ A) ∧
      ∃ V W : Matrix J J R, V * W = 1 ∧ W * V = 1 ∧ A*V = V*over R jordan :=
  ⟨over R T,over R D,lift_invariant R,lift_tangent R,lift_sixth R,lift_nil R,
   lift_moment R,not_graded,over R basis,over R reverseBasis,blocks R⟩

end KSSeven