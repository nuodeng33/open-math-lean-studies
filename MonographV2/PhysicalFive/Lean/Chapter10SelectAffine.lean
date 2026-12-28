import Chapter10SelectResponses
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Inverting the three affine errors, with their actual first derivative. -/

namespace StructureCompetition.Physical45.CompensationRoots.Selection
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2800000

open Set

def errors (y : ℝ) (w θ : Triple) : Triple :=
  let g := upperStraight (θ 0) (θ 1) (θ 2) y
  fun i => g (w i) - (g 0 + w i * deriv g 0)

theorem errors_assign {y : ℝ} {w : Triple} (hy : y ∈ Ioo lo hi) (hp : Phi y = 0)
    (hw : Positions y w) (d : Triple) : errors y w (assign y w d).param = d := by
  have h := assign_fits hy hp w d
  let p := assign y w d
  funext i
  change p.curve y (w i) - (p.curve y 0 + w i * deriv (p.curve y) 0) = d i
  rw [h.value _ (Or.inr (hw.root i)), h.value _ (Or.inl rfl), h.slope.deriv,
      signal_value hw d i]
  ring

private theorem shift_param (p q b : Datum) (t : ℝ) :
    (shift p q b t).param = p.param + t • (q.param - b.param) := by
  funext i
  fin_cases i <;> rfl

def columns (a b c : Triple) : Triple →ₗ[ℝ] Triple where
  toFun d := d 0 • a + d 1 • b + d 2 • c
  map_add' d e := by simp only [Pi.add_apply, add_smul]; abel
  map_smul' t d := by
    change (t*d 0) • a + (t*d 1) • b + (t*d 2) • c = t • (d 0 • a + d 1 • b + d 2 • c)
    rw [mul_smul, mul_smul, mul_smul, smul_add, smul_add]

def response (y : ℝ) (w : Triple) : Triple →ₗ[ℝ] Triple :=
  let z := (center y).param
  columns ((unitDatum y (w 0) (w 1) (w 2)).param - z)
          ((unitDatum y (w 1) (w 2) (w 0)).param - z)
          ((unitDatum y (w 2) (w 0) (w 1)).param - z)

theorem assign_param (y : ℝ) (w d : Triple) :
    (assign y w d).param = (center y).param + response y w d := by
  dsimp only [assign]
  rw [shift_param, shift_param, shift_param]
  have h (z a b c : Triple) : z+a+b+c = z+(a+b+c) := by abel
  exact h _ _ _ _

theorem errors_response {y : ℝ} {w : Triple} (hy : y ∈ Ioo lo hi) (hp : Phi y = 0)
    (hw : Positions y w) (d : Triple) :
    errors y w ((center y).param + response y w d) = d := by
  rw [← assign_param, errors_assign hy hp hw]

theorem response_bijective {y : ℝ} {w : Triple} (hy : y ∈ Ioo lo hi) (hp : Phi y = 0)
    (hw : Positions y w) : Function.Bijective (response y w) := by
  have inj : Function.Injective (response y w) := by
    intro d e h
    exact (errors_response hy hp hw d).symm.trans
      ((congrArg (fun v => errors y w ((center y).param + v)) h).trans
        (errors_response hy hp hw e))
  exact ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩

/-- The actual order-zero errors form a nonsingular affine system. -/
theorem exact_coordinates {y : ℝ} {w : Triple} (hy : y ∈ Ioo lo hi) (hp : Phi y = 0)
    (hw : Positions y w) :
    ∃ A : Triple ≃ₗ[ℝ] Triple, ∀ θ, errors y w θ = A (θ - (center y).param) := by
  let B := LinearEquiv.ofBijective (response y w) (response_bijective hy hp hw)
  refine ⟨B.symm, ?_⟩
  intro θ
  obtain ⟨d, hd⟩ := B.surjective (θ - (center y).param)
  rw [← hd, B.symm_apply_apply]
  have hh : θ = (center y).param + response y w d := by
    change θ = (center y).param + B d
    rw [hd, add_comm, sub_add_cancel]
  exact (congrArg (errors y w) hh).trans (errors_response hy hp hw d)

theorem errors_bijective {y : ℝ} {w : Triple} (hy : y ∈ Ioo lo hi) (hp : Phi y = 0)
    (hw : Positions y w) : Function.Bijective (errors y w) := by
  obtain ⟨A, h⟩ := exact_coordinates hy hp hw
  constructor
  · intro x z g
    rw [h x, h z] at g
    simpa only [sub_add_cancel] using congrArg (fun t => t + (center y).param) (A.injective g)
  · exact fun d => ⟨_, errors_assign hy hp hw d⟩

theorem assign_zero (y : ℝ) (w : Triple) : assign y w 0 = center y := by
  simp [assign, shift]

theorem assign_continuous (y : ℝ) (w : Triple) :
    Continuous (fun d => (assign y w d).param) := by
  simp_rw [assign_param]
  exact continuous_const.add (response y w).continuous_of_finiteDimensional

#print axioms exact_coordinates
#print axioms errors_bijective
#print axioms assign_continuous
end
end StructureCompetition.Physical45.CompensationRoots.Selection
