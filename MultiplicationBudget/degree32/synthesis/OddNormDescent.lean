import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic

namespace MF25.OddNormDescent

/-- Transfer along both sides of the compositum. The bottom quadratic
extension need only have degree two. Split the odd power by an actual norm. -/
theorem descends {K E F L : Type*} [Field K] [Field E] [Field F] [Field L]
    [Algebra K E] [Algebra K F] [Algebra K L] [Algebra E L] [Algebra F L]
    [IsScalarTower K E L] [IsScalarTower K F L]
    [FiniteDimensional K E] [FiniteDimensional K F]
    [FiniteDimensional E L] [FiniteDimensional F L]
    (hF : Module.finrank K F=2) (odd : Odd (Module.finrank K E))
    (a : K) (ha : a ≠ 0) (z : L)
    (hz : Algebra.norm E z=algebraMap K E a) :
    ∃ y : F, Algebra.norm K y=a := by
  obtain ⟨m, hm⟩ := odd
  have transfer : Algebra.norm K (Algebra.norm F z) = a^(2*m+1) := by
    rw [Algebra.norm_norm, ← Algebra.norm_norm (S:=E),hz,Algebra.norm_algebraMap,hm]
  refine ⟨Algebra.norm F z * algebraMap K F (a^m)⁻¹, ?_⟩
  rw [map_mul,transfer,Algebra.norm_algebraMap,hF, pow_succ, mul_comm 2 m, pow_mul]
  field_simp

#print axioms descends
end MF25.OddNormDescent
