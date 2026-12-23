module

public import StructureCompetition.SevenMarks.Ordered
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! SEVEN-MARK-MAX §3. Closure of coefficientwise analytic polynomial families under actual multiplication. -/
@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

def Family (u : Source) (f : Source → ℝ[X]) :=
  ∀ i, AnalyticAt ℝ (fun z => (f z).coeff i) u

variable {u : Source} {f g : Source → ℝ[X]}

theorem Family.constant (u : Source) (p : ℝ[X]) : Family u (fun _ => p) :=
  fun _ => analyticAt_const

theorem Family.scalar {a : Source → ℝ} (h : AnalyticAt ℝ a u) :
    Family u (fun z => C (a z)) := by
  intro i
  by_cases hi : i = 0
  · subst i
    simpa only [coeff_C_zero] using h
  simp only [coeff_C,hi,ite_false]
  exact analyticAt_const

theorem Family.add (h : Family u f) (k : Family u g) : Family u (fun z => f z + g z) := by
  intro i
  simp only [coeff_add]
  exact (h i).add (k i)

theorem Family.mul (h : Family u f) (k : Family u g) : Family u (fun z => f z * g z) := by
  intro i
  simp only [coeff_mul]
  exact Finset.analyticAt_fun_sum _ (fun p _ => (h p.1).mul (k p.2))

theorem Family.sq (h : Family u f) : Family u (fun z => (f z)^2) := by
  simpa only [pow_two] using h.mul h

def moving (d : Data) (z : Source) := perturb d.P z.1.1

set_option maxHeartbeats 1200000 in
theorem moving_upper (d : Data) (u : Source) : Family u (fun z => (moving d z).H) := by
  unfold Prefix.H
  repeat' first
    | apply Family.add
    | exact Family.constant _ _
    | apply Family.mul
    | apply Family.scalar
  all_goals simp only [moving,perturb];apply ContDiffAt.analyticAt;fun_prop

theorem moving_lower (d : Data) (u : Source) : Family u (fun z => (moving d z).L) := by
  unfold Prefix.L quartic
  repeat' first
    | apply Family.add
    | exact Family.constant _ _
    | apply Family.mul
    | apply Family.scalar
  all_goals simp only [moving,perturb];apply ContDiffAt.analyticAt;fun_prop

theorem moving_top (d : Data) (u : Source) : Family u (fun z => (moving d z).T) :=
  (moving_upper d u).mul (moving_lower d u)

end
end StructureCompetition.SevenMarks
