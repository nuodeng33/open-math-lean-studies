import OrbitPlane

open StructureCompetition SupportChoice Set Filter Topology Module
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace OrbitBudget
variable {I G J : Type} [Fintype I] [Fintype G] [Fintype J]

variable [DecidableEq I] (u : G → V I)

/-- Orthogonality of the frequency columns. Rows need not be orthogonal. -/
def Ortho : Prop := ∀ i j, (∑ g, conj (u g i) * u g j) =
    if i = j then (Fintype.card G : ℂ) else 0

theorem fourier_column (o : Ortho u) (x : V I) :
    (∑ g, ‖⟪u g, x⟫_ℂ‖ ^ 2) = Fintype.card G * ‖x‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_mul, Complex.ofReal_natCast]
  simp only [Complex.ofReal_sum]
  simp only [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [PiLp.inner_apply, RCLike.inner_apply, map_sum, map_mul, starRingEnd_self_apply]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  calc
    _ = ∑ j, (x j * conj (x i)) * ∑ g, conj (u g j) * u g i := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ => by ring
    _ = _ := by
      simp_rw [show ∀ j, (∑ g, conj (u g j) * u g i) = _ from fun j => o j i]
      simp [mul_comm]

theorem batch_energy (o : Ortho u) (x : Batch I J) :
    (∑ g, energy (u g) x) = Fintype.card G * ‖x‖ ^ 2 := by
  unfold energy
  rw [Finset.sum_comm, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => fourier_column u o (x j)

end OrbitBudget
