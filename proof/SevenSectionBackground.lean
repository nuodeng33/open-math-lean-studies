module

public import SevenSectionFrame
public import WeakRootBranch

@[expose] public section

/-! Coefficientwise analyticity of the background change on the raw 45-coordinate space. -/
namespace Chapter10.WeakJacobian.Paper.SquareChart
open Polynomial Filter Topology
open StructureCompetition.PencilSelection (Prefix quartic)
open StructureCompetition.SignedGluing StructureCompetition.SevenMarks
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 2400000

def RawFamily (u : Raw45) (f : Raw45 → ℝ[X]) :=
  ∀ i, AnalyticAt ℝ (fun z => (f z).coeff i) u

variable {u : Raw45} {f g : Raw45 → ℝ[X]}

theorem RawFamily.constant (u : Raw45) (p : ℝ[X]) : RawFamily u (fun _ => p) :=
  fun _ => analyticAt_const

theorem RawFamily.scalar {a : Raw45 → ℝ} (h : AnalyticAt ℝ a u) :
    RawFamily u (fun z => C (a z)) := by
  intro i
  by_cases hi : i = 0
  · subst i
    simpa only [coeff_C_zero] using h
  simp only [coeff_C,hi,ite_false]
  exact analyticAt_const

theorem RawFamily.add (h : RawFamily u f) (k : RawFamily u g) : RawFamily u (fun z => f z + g z) := by
  intro i
  simp only [coeff_add]
  exact (h i).add (k i)

theorem RawFamily.mul (h : RawFamily u f) (k : RawFamily u g) : RawFamily u (fun z => f z * g z) := by
  intro i
  simp only [coeff_mul]
  exact Finset.analyticAt_fun_sum _ (fun p _ => (h p.1).mul (k p.2))

theorem moving_upper (u : Raw45) : RawFamily u (fun z => (rawPrefix z).H) := by
  unfold Prefix.H
  repeat' first
    | apply RawFamily.add
    | exact RawFamily.constant _ _
    | apply RawFamily.mul
    | apply RawFamily.scalar
  all_goals simp only [rawPrefix];apply ContDiffAt.analyticAt;fun_prop

theorem moving_lower (u : Raw45) : RawFamily u (fun z => (rawPrefix z).L) := by
  unfold Prefix.L quartic
  repeat' first
    | apply RawFamily.add
    | exact RawFamily.constant _ _
    | apply RawFamily.mul
    | apply RawFamily.scalar
  all_goals simp only [rawPrefix];apply ContDiffAt.analyticAt;fun_prop

theorem moving_top (u : Raw45) : RawFamily u (fun z => (rawPrefix z).T) :=
  (moving_upper u).mul (moving_lower u)

theorem smooth_old (u : Raw45) (a b c d e f : Fin 45) :
    DifferentiableAt ℝ (fun z : Raw45 =>
      oldVector (rawOld (rawPrefix z) (z a) (z b) (z c) (z d) (z e) (z f))) u := by
  have h : RawFamily u (fun z => rawOld (rawPrefix z) (z a) (z b) (z c) (z d) (z e) (z f)) := by
    unfold rawOld
    repeat' first
      | exact moving_top u
      | exact moving_upper u
      | exact moving_lower u
      | apply RawFamily.add
      | exact RawFamily.constant _ _
      | apply RawFamily.mul
      | apply RawFamily.scalar
    all_goals apply ContDiffAt.analyticAt; fun_prop
  apply differentiableAt_pi.mpr
  intro i
  fin_cases i
  · exact (h 0).differentiableAt
  · exact (h 1).differentiableAt
  · exact (h 2).differentiableAt
  · exact (h 4).differentiableAt
  · exact (h 8).differentiableAt
  · exact (h 12).differentiableAt

theorem background_smooth (u : Raw45) :
    DifferentiableAt ℝ (fun z => background (rawData z)) u := by
  unfold background
  refine DifferentiableAt.prodMk ?_ (DifferentiableAt.prodMk ?_ (DifferentiableAt.prodMk ?_
    ((smooth_old u 27 28 29 30 31 32).prodMk ((smooth_old u 33 34 35 36 37 38).prodMk
      (smooth_old u 39 40 41 42 43 44)))))
  · apply differentiableAt_pi.mpr
    intro i
    fin_cases i <;> simp [rawData,rawPrefix] <;> fun_prop
  · apply differentiableAt_pi.mpr
    intro i
    fin_cases i <;> simp [rawData,rawUpperArm,quadVector] <;> fun_prop
  · apply differentiableAt_pi.mpr
    intro i
    fin_cases i <;> simp [rawData] <;> fun_prop

#print axioms background_smooth
end
end Chapter10.WeakJacobian.Paper.SquareChart
