import OrbitZeroAffine
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! Coefficientwise first variations of ordinary polynomial families at the origin. -/
namespace MF25.FullOrbit
open Polynomial StructureCompetition.PrefixFamilies Filter Topology
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 1300000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Jet (f df : E → ℝ[X]) : Prop where
  smooth : ∀ k, AnalyticAt ℝ (fun x => (f x).coeff k) 0
  slope : ∀ v k, HasDerivAt (fun t : ℝ => (f (t • v)).coeff k) ((df v).coeff k) 0

namespace Jet
variable {f g df dg : E → ℝ[X]}

theorem const (p : ℝ[X]) : Jet (E:=E) (fun _ => p) (fun _ => 0) where
  smooth _ := analyticAt_const
  slope _ k := by simpa using (hasDerivAt_const (0:ℝ) (p.coeff k))

theorem add (hf : Jet f df) (hg : Jet g dg) :
    Jet (fun x => f x + g x) (fun v => df v + dg v) where
  smooth k := by simp only [coeff_add]; exact (hf.smooth k).add (hg.smooth k)
  slope v k := by simp only [coeff_add]; exact (hf.slope v k).add (hg.slope v k)

theorem sub (hf : Jet f df) (hg : Jet g dg) :
    Jet (fun x => f x - g x) (fun v => df v - dg v) where
  smooth k := by simp only [coeff_sub]; exact (hf.smooth k).sub (hg.smooth k)
  slope v k := by simp only [coeff_sub]; exact (hf.slope v k).sub (hg.slope v k)

theorem mul (hf : Jet f df) (hg : Jet g dg) :
    Jet (fun x => f x * g x) (fun v => df v * g 0 + f 0 * dg v) where
  smooth k := by
    simp only [coeff_mul]
    exact Finset.analyticAt_fun_sum _ (fun p _ => (hf.smooth p.1).mul (hg.smooth p.2))
  slope v k := by
    simp only [coeff_add,coeff_mul,← Finset.sum_add_distrib]
    refine HasDerivAt.fun_sum (fun p _ => ?_)
    have h := (hf.slope v p.1).mul (hg.slope v p.2)
    rw [zero_smul] at h
    exact h

theorem sum {ι : Type} (s : Finset ι) (a b : ι → E → ℝ[X])
    (h : ∀ i ∈ s, Jet (a i) (b i)) :
    Jet (fun x => ∑ i ∈ s, a i x) (fun v => ∑ i ∈ s, b i v) where
  smooth k := by
    simp only [finsetSum_coeff]
    exact Finset.analyticAt_fun_sum _ (fun i hi => (h i hi).smooth k)
  slope v k := by
    simp only [finsetSum_coeff]
    exact HasDerivAt.fun_sum (fun i hi => (h i hi).slope v k)

theorem coord {n : ℕ} (i : Fin n) :
    Jet (fun x : Fin n → ℝ => C (x i)) (fun v => C (v i)) where
  smooth k := by
    by_cases hk : k = 0
    · subst k; simp only [coeff_C_zero]; apply ContDiffAt.analyticAt; fun_prop
    simp only [coeff_C,hk,ite_false]
    exact analyticAt_const
  slope v k := by
    by_cases hk : k = 0
    · subst k
      simpa [Pi.smul_apply,smul_eq_mul] using (hasDerivAt_id' (0:ℝ)).mul_const (v i)
    simp only [coeff_C,hk,ite_false]
    exact hasDerivAt_const _ _

theorem columns {n : ℕ} (a : Fin n → ℝ[X]) :
    Jet (fun x : Fin n → ℝ => ∑ i, C (x i) * a i) (fun v => ∑ i, C (v i) * a i) := by
  apply sum (E := Fin n → ℝ) Finset.univ (fun i x => C (x i) * a i) (fun i v => C (v i) * a i)
  intro i _
  simpa only [mul_zero,add_zero] using (coord i).mul (const (a i))

theorem perturb {n : ℕ} (p : ℝ[X]) (a : Fin n → ℝ[X]) :
    Jet (fun x : Fin n → ℝ => p + ∑ i, C (x i) * a i) (fun v => ∑ i, C (v i) * a i) := by
  simpa only [zero_add] using (const p).add (columns a)

#print axioms mul
#print axioms perturb
end Jet
end
end MF25.FullOrbit
