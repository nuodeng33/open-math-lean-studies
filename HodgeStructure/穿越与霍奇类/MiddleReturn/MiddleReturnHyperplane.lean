import MiddleReturnNonzero

namespace MiddleReturn

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V] [Module K V]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem scalar_ker (x : V) {D : K} (hD : D ≠ 0) (hx : D • x = 0) :
    x = 0 := (smul_eq_zero.mp hx).resolve_left hD

theorem perturbed_ker (l : V →ₗ[K] K) (x y : V) {D : K} (hD : 0 < D)
    (he : 0 ≤ l y) (hx : D • x + l x • y = 0) : x = 0 := by
  have h := congrArg l hx
  rw [map_add,map_smul,map_smul,map_zero,smul_eq_mul,smul_eq_mul,
    mul_comm (l x),← add_mul] at h
  have hz := (mul_eq_zero.mp h).resolve_left (add_pos_of_pos_of_nonneg hD he).ne'
  rw [hz,zero_smul,add_zero] at hx
  exact scalar_ker x hD.ne' hx

theorem diagonal_ker (b : V →ₗ[K] V →ₗ[K] K) (x : V)
    (h : ∀ v : V, (∀ w, b v w = 0) → v = 0)
    {D : K} (hD : 0 < D) (hx : ∀ w, D * b x w = 0) : x = 0 := by
  exact h x fun w => (mul_eq_zero.mp (hx w)).resolve_left hD.ne'

end MiddleReturn
