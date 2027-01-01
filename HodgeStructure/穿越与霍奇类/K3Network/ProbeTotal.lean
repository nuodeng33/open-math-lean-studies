import ProbeEigen

namespace KSProbe
open Matrix
open scoped Classical
variable {K I T W : Type} [Field K] [Fintype I] [Fintype T]
  [DecidableEq I] [AddCommGroup W] [Module K W]

/-- The full quadratic test with vector-valued coefficients. -/
def probe (A : Matrix I T K) (u : I → W) (d : T → K) : W :=
  ∑ i, ((A *ᵥ d) i) ^ 2 • u i

theorem polar (A : Matrix I T K) (u : I → W) (l : Module.Dual K W) (j k : T) :
    l (probe A u (Pi.single j 1 + Pi.single k 1)) -
      l (probe A u (Pi.single j 1)) - l (probe A u (Pi.single k 1)) =
        2 * (Aᵀ * diagonal (l ∘ u) * A) j k := by
  simp only [probe, map_sum, map_smul, mulVec_add, mulVec_single_one, Pi.add_apply,
    smul_eq_mul, ← Finset.sum_sub_distrib]
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_diagonal, transpose_apply, Function.comp_apply, Matrix.col]
  ring

theorem same [CharZero K] (A B : Matrix I T K) (u v : I → W)
    (h : ∀ d, probe A u d = probe B v d) : SameGram A B u v := by
  intro l
  ext j k
  apply mul_left_cancel₀ (show (2:K) ≠ 0 from two_ne_zero)
  rw [← polar, ← polar, h, h, h]

end KSProbe
