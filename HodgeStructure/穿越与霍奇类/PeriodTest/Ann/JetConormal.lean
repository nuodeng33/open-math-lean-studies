import JetQuadratic

/-! The determinant of any gradient decomposition transfers to the quadratic form. -/
namespace SecondJet
open Matrix

variable {ι R S K : Type*} [Fintype ι] [DecidableEq ι] [CommRing S] [CommRing R]
  [Field K] [Algebra K S] [Algebra K R] {d s : ℕ} {t : TraceData K S R d s}

namespace JetInput

variable (u : JetInput t ι)

def gradientCoeffs (A : Matrix ι ι S) (k j : ι) : S :=
  ∑ i, (u.δ k (A i j) * u.h i + u.δ k (u.h i) * (A i j + A j i))

theorem reconstruct (A : Matrix ι ι S)
    (ha : u.F = ∑ i, ∑ j, A i j * (u.h i * u.h j)) (k : ι) :
    u.δ k u.F = ∑ j, u.gradientCoeffs A k j * u.h j := by
  have hh : ∀ i j, u.δ k (A i j * (u.h i * u.h j)) =
      (u.δ k (A i j) * u.h i + u.δ k (u.h i) * A i j) * u.h j +
      u.δ k (u.h j) * A i j * u.h i := by
    intro i j
    rw [u.leib, u.leib, mul_add, add_mul, add_assoc]
    congr 1
    · ac_rfl
    · congr 1 <;> ac_rfl
  rw [ha]
  simp only [map_sum, hh, Finset.sum_add_distrib, gradientCoeffs, mul_add, Finset.sum_mul,
    add_mul]
  rw [Finset.sum_comm (f := fun (i j : ι) ↦ u.δ k (A i j) * u.h i * u.h j),
    Finset.sum_comm (f := fun (i j : ι) ↦ u.δ k (u.h i) * A i j * u.h j)]
  ac_rfl

theorem sameGradient
    (syz : ∀ r : ι → S, (∑ j, r j * u.h j) = 0 → ∀ j, t.π (r j) = 0)
    (A : Matrix ι ι S) (ha : u.F = ∑ i, ∑ j, A i j * (u.h i * u.h j)) :
    Matrix.of (fun i j ↦ t.π (u.c i j)) = u.Dᵀ * t.π.mapMatrix (A + Aᵀ) := by
  ext k j
  have z : (∑ b, (u.c k b - u.gradientCoeffs A k b) * u.h b) = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← u.expand, ← u.reconstruct A ha, sub_self]
  have eq := syz (fun b ↦ u.c k b - u.gradientCoeffs A k b) z j
  rw [map_sub] at eq
  rw [Matrix.of_apply, sub_eq_zero.mp eq, Matrix.mul_apply]
  simp [gradientCoeffs, D, map_sum, map_mul t.π, u.zero]

theorem nonzeroSym
    (syz : ∀ r : ι → S, (∑ j, r j * u.h j) = 0 → ∀ j, t.π (r j) = 0)
    (polar : (Matrix.of fun i j ↦ t.π (u.c i j)).det ≠ 0)
    (A : Matrix ι ι S) (ha : u.F = ∑ i, ∑ j, A i j * (u.h i * u.h j)) :
    (A + Aᵀ).det ≠ 0 := by
  intro hz
  apply polar
  rw [u.sameGradient syz A ha, Matrix.det_mul, ← RingHom.map_det, hz, map_zero, mul_zero]

end JetInput
end SecondJet
