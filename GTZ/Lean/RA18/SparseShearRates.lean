module

public import RA18.SparseShearCoordinates
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Recompute one vector of prices exactly in the original quadratic basis. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Shear
open Matrix Finset Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι] {r : ℕ}
    {A B : Matrix ι (Fin r) ℝ} {w v b : ι → ℝ} {h x : Fin r → ℝ} {S : Finset ι}

namespace Coordinates
variable (C : Coordinates A b h)

def target (w : ι → ℝ) (k t : ℝ) : ι → ℝ :=
  w - (t^2 * k) • C.R

def rates (w : ι → ℝ) (k t : ℝ) : ι → ℝ :=
  (C.mix t).det⁻¹ • ((C.mix t).adjugate *ᵥ C.target w k t)

variable {k : ℝ}

theorem zero : C.mix 0 = 1 := by simp [mix]

theorem initial (w : ι → ℝ) : C.rates w k 0 = w := by simp [rates,target,zero]

theorem cont : Continuous C.mix := by
  unfold mix
  fun_prop

theorem limit (w : ι → ℝ) : Tendsto (C.rates w k) (𝓝 0) (𝓝 w) := by
  have hc : ContinuousAt (C.rates w k) 0 := by
    have ht : Continuous (C.target w k) := by unfold target;fun_prop
    exact (C.cont.matrix_det.continuousAt.inv₀ (by simp [zero])).smul
      (C.cont.matrix_adjugate.matrix_mulVec ht).continuousAt
  simpa only [initial] using hc.tendsto

theorem solves (w : ι → ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), C.mix t *ᵥ C.rates w k t = C.target w k t := by
  have he : (C.mix 0).det ≠ 0 := by simp [zero]
  filter_upwards [C.cont.matrix_det.continuousAt.eventually (isOpen_ne.mem_nhds he)] with t ht
  change (C.mix t).det ≠ 0 at ht
  rw [rates,mulVec_smul,mulVec_mulVec,mul_adjugate,smul_mulVec,
    one_mulVec,smul_smul,inv_mul_cancel₀ ht,one_smul]

theorem covariance (w : ι → ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, cost (move A b h t) (C.rates w k t) x = cost A w x - t^2 * k * (h ⬝ᵥ x)^2 := by
  filter_upwards [C.solves (k := k) w] with t ht x
  rw [C.eval,ht,target,← C.dir]
  simp only [cost,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,mul_assoc,
    sum_sub_distrib,mul_sum]

theorem comparison (hp : Split A w b h k) (hm : Minimum A w) :
    ∀ᶠ t : ℝ in 𝓝 0, Obstructed (move A b h t) (C.rates w k t) ∧
      (∑ i, w i) ≤ ∑ i, C.rates w k t i :=
  hp.fixed hm _ (C.limit w) (C.covariance w)

end Coordinates

end RA18.Weight.Shear
