module

public import LogRank.EquinoxForce

/-! Average squared correlations as the mass of a mixed Gram matrix. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.River

open Finset Real
open scoped Classical
open Matrix Moment Angle Compression Equinox
variable {X Y H J Z W : Type} [Fintype H] [Fintype J] [Fintype Z] [Fintype W]
  {f : X → Y → Bool} {U : Finset X} {T : Finset Y}
  {x : X → H → ℝ} {y : Y → H → ℝ} {L c a b ε η : ℝ}
  {m n k r : ℕ}


def mixed (U : Finset X) (T : Finset Y) (x : X → H → ℝ) (y : Y → H → ℝ) :=
  Moment.avg U (fun i => Moment.avg T (fun j => (x i ⬝ᵥ y j)^2))

def weight (U : Finset X) (x : X → H → ℝ) := mixed U U x x

theorem mixed_matrix (U : Finset X) (T : Finset Y) (x : X → H → ℝ) (y : Y → H → ℝ) :
    mixed U T x y = mass (layer U x * (layer T y)ᵀ) := by
  have he (i : X) : Moment.avg T (fun j => (x i ⬝ᵥ y j)^2) =
      test (layer T y) (x i) := by
    rw [Moment.avg,← Finset.sum_attach T (fun j => (x i ⬝ᵥ y j)^2),Finset.sum_div,
      test,← en, en_sum]
    change (∑ j : ↥T, (x i ⬝ᵥ y j)^2/(T.card:ℝ)) = ∑ j : ↥T,
      (((√(T.card:ℝ))⁻¹ • y j) ⬝ᵥ x i)^2
    refine sum_congr rfl fun j _ => ?_
    rw [smul_dotProduct,smul_eq_mul,dotProduct_comm,mul_pow,inv_pow,
      Real.sq_sqrt (by positivity),div_eq_inv_mul]
  rw [mixed,← mass_trans,transpose_mul,transpose_transpose,layer_test]
  exact avg_congr fun i _ => he i

end LogRank.River
