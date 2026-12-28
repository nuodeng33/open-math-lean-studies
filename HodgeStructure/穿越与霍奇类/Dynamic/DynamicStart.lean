import RealSamples
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
open Finset Filter OrderWindow
open scoped Topology Classical
noncomputable section
namespace ScalarDecision

variable {s n : ℕ} {T : Finset ℕ}

/-- Positive weights (first vector) and positive sites (second vector). -/
abbrev Point (s : ℕ) := (Fin s → ℝ) × (Fin s → ℝ)

def Interior (x : Point s) : Prop :=
  (∀ i, 0 < x.1 i) ∧ (∀ i, 0 < x.2 i)

def base (s : ℕ) : Point s :=
  (fun _ => 1, fun i => (i.val : ℝ) + 1)

theorem base_pos (s : ℕ) : Interior (base s) :=
  ⟨fun _ => one_pos, fun i => by simp only [base]; positivity⟩

theorem base_distinct (s : ℕ) : Function.Injective (base s).2 := by
  intro i j h
  simp only [base,add_left_inj,Nat.cast_inj] at h
  exact Fin.ext h

theorem interior_near (s : ℕ) : ∀ᶠ x in 𝓝 (base s), Interior x := by
  have h := base_pos s
  have hw : ∀ᶠ x in 𝓝 (base s), ∀ i, 0 < x.1 i :=
    Filter.eventually_all.mpr fun i => ((continuous_apply i).comp continuous_fst).continuousAt
      |>.eventually (lt_mem_nhds (h.1 i))
  have ha : ∀ᶠ x in 𝓝 (base s), ∀ i, 0 < x.2 i :=
    Filter.eventually_all.mpr fun i => ((continuous_apply i).comp continuous_snd).continuousAt
      |>.eventually (lt_mem_nhds (h.2 i))
  exact hw.and ha

def sample (k : ℕ) (x : Point s) : ℝ :=
  ∑ i, x.1 i * (x.2 i)^k

def dx (i : Fin s) : Point s →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)

def dy (i : Fin s) : Point s →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)

def tangent (s k : ℕ) : Point s →L[ℝ] ℝ :=
  ∑ i : Fin s, (((k:ℝ)*(base s).2 i^(k-1)) • dy i + ((base s).2 i)^k • dx i)

theorem sample_deriv (s k : ℕ) : HasStrictFDerivAt (sample k) (tangent s k) (base s) := by
  unfold sample tangent
  apply HasStrictFDerivAt.fun_sum
  intro i _
  have h := (dx i).hasStrictFDerivAt (x := base s)
  have g := (dy i).hasStrictFDerivAt (x := base s)
  have hh := h.mul (g.pow k)
  have he : dx i (base s) = 1 := rfl
  rw [he,one_smul,nsmul_eq_mul] at hh
  exact hh

theorem tangent_eval (v : Point s) (k : ℕ) :
    tangent s k v = ∑ i, (((k:ℝ)*(base s).2 i^(k-1))*v.2 i + (base s).2 i^k*v.1 i) := by
  simp [tangent,dx,dy]

def price (η : ℝ) (n : ℕ) (x : Point s) :=
  ∑ i ∈ range n, η^(i+1) * sample (i+1) x

def change (η : ℝ) (n s : ℕ) : Point s →L[ℝ] ℝ :=
  ∑ i ∈ range n, η^(i+1) • tangent s (i+1)

theorem price_deriv (η : ℝ) (n s : ℕ) :
    HasStrictFDerivAt (price η n) (change η n s) (base s) :=
  HasStrictFDerivAt.fun_sum (fun i _ => (sample_deriv s (i+1)).const_mul (η^(i+1)))

end ScalarDecision
end
