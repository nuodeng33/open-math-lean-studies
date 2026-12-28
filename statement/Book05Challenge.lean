module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Asymptotics.Basic
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# A two-term law for polynomial evaluation

Chapter 5 of Structural Competition in Computation, second edition.
The budget counts products of polynomials with free linear operations.
At each degree the leading coefficient must be nonzero before closure.
The main result gives both forms of the second term for the real
threshold, with eventual positivity of the deficit. The separate
algebraic comparison is at the scale of the leading term.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace MultiplicationBudget
open Polynomial

variable {K : Type*} [Field K]

abbrev Space (K : Type*) [Field K] := Submodule K K[X]

/-- Exactly n further multiplication gates; a gate can be redundant. -/
inductive Computes {K : Type*} [Field K] : Space K → ℕ → K[X] → Prop where
  | finish {V p} (hp : p ∈ V) : Computes V 0 p
  | gate {V n p f g} (hf : f ∈ V) (hg : g ∈ V)
      (rest : Computes (V ⊔ Submodule.span K {f * g}) n p) : Computes V (n + 1) p

end MultiplicationBudget

namespace MultiplicationBudget
open Polynomial

noncomputable def inputs (K : Type*) [Field K] : Space K := Submodule.span K {1, X}

end MultiplicationBudget

namespace MultiplicationBudget.RationalChart
open Polynomial

@[expose] def outputs (m r : ℕ) : Set (Fin (r+1) → ℝ) :=
  {v | ∃ p : ℝ[X], ∃ n ≤ m, Computes (inputs ℝ) n p ∧
    p.natDegree = r ∧ ∀ i : Fin (r+1), v i = p.coeff i}

end MultiplicationBudget.RationalChart

namespace MultiplicationBudget.AlgebraicBoundary
open Polynomial

/-- Keep the leading coefficient nonzero, also at degree zero. -/
def exactOutputs (m r : ℕ) : Set (Fin (r+1) → ℝ) :=
  {v | v (Fin.last r) ≠ 0 ∧ v ∈ RationalChart.outputs m r}

def DenseAt (m r : ℕ) : Prop :=
  ∀ v : Fin (r+1) → ℝ, v (Fin.last r) ≠ 0 → v ∈ closure (exactOutputs m r)

def NoIdentity (m r : ℕ) : Prop :=
  ∀ q : MvPolynomial (Fin (r+1)) ℚ,
    (∀ v ∈ exactOutputs m r, MvPolynomial.aeval v q = 0) → q = 0

noncomputable def d (m : ℕ) := sSup {r | DenseAt m r}
noncomputable def D (m : ℕ) := sSup {r | NoIdentity m r}
noncomputable def gap (m : ℕ) := D m - d m

end MultiplicationBudget.AlgebraicBoundary

namespace MultiplicationBudget.SecondTerm
open AlgebraicBoundary Polynomial Filter Asymptotics

/-- Real subtraction avoids truncating the deficit at small budgets. -/
def deficit (m : ℕ) : ℝ := (m : ℝ)^2 - (d m : ℝ)
def T (m : ℕ) : ℝ := Real.logb 2 (m : ℝ)
def V (m : ℕ) : ℝ := Real.logb 2 (T m)
def scale (m : ℕ) : ℝ := (m : ℝ)^2 / (T m)^2
def leading (m : ℕ) : ℝ := (m : ℝ)^2 / (T m + V m)
def expansion (m : ℕ) : ℝ := (m : ℝ)^2 / T m - (m : ℝ)^2 * V m / (T m)^2
def normalized (m : ℕ) : ℝ := (m : ℝ)^2 / deficit m - (T m + V m)

def Fractional : Prop := (fun m => deficit m - leading m) =O[atTop] scale
def TwoTerm : Prop := (fun m => deficit m - expansion m) =O[atTop] scale
def BoundedRemainder : Prop := normalized =O[atTop] (fun _ => (1:ℝ))

/-- No exact-degree stratum above the upper threshold is dense. -/
def ReverseBound : Prop := ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
  ∀ r : ℕ, (m : ℝ)^2 - leading m + C * scale m < r → ¬ DenseAt m r

/-- The all-target construction requested in GENERAL-TAPERED.md. -/
def ExactThrough : Prop := ∃ C : ℝ, ∀ᶠ m : ℕ in atTop,
  ∀ p : ℝ[X], (p.natDegree : ℝ) ≤ (m : ℝ)^2 - leading m - C * scale m →
    ∃ n ≤ m, Computes (inputs ℝ) n p

end MultiplicationBudget.SecondTerm

namespace MultiplicationBudget.RollingFourier
open Filter

/-- Two expansions, a bounded reciprocal remainder and eventual positive deficit for the real same-degree threshold. -/
theorem chapter5_formula_one_all_forms :
    SecondTerm.Fractional ∧ SecondTerm.TwoTerm ∧
      SecondTerm.BoundedRemainder ∧ ∀ᶠ m : ℕ in atTop, 0 < SecondTerm.deficit m := by sorry

/-- Uniform failure of density above the stated asymptotic upper threshold. -/
theorem chapter5_reverse_bound : SecondTerm.ReverseBound := by sorry

end MultiplicationBudget.RollingFourier

namespace MultiplicationBudget.TaperedConstruction
open Filter Polynomial SecondTerm

/-- A single threshold with constant 48 works for every real polynomial below it, for all sufficiently large budgets. -/
theorem real_evaluation :
    ∀ᶠ m : ℕ in atTop,
      ∀ p : ℝ[X], (p.natDegree:ℝ) ≤ (m:ℝ)^2-leading m-48*scale m →
        ∃ n ≤ m, Computes (inputs ℝ) n p := by sorry

/-- The forward estimate supplies exact computation throughout the lower range. -/
theorem exact_through : ExactThrough := by sorry

/-- Given the construction, the two-term estimate is equivalent to the reverse bound. -/
theorem two_term_iff_reverse : TwoTerm ↔ ReverseBound := by sorry

end MultiplicationBudget.TaperedConstruction

namespace MultiplicationBudget.Variations
open SecondTerm

def measured (a : ℕ → ℕ) (m : ℕ) := ((m:ℝ)^2-a m)*T m/(m:ℝ)^2

end MultiplicationBudget.Variations

namespace MultiplicationBudget.SharpLimits
open AlgebraicBoundary Variations SecondTerm Filter Topology Asymptotics
variable {c : ℝ}

/-- Every constant below one eventually gives a nontrivial equation in each degree this close to the square. -/
theorem sharp_obstruction (hc : c < 1) :
    ∀ᶠ m : ℕ in atTop, ∀ r : ℕ,
      (m:ℝ)^2-c*(m:ℝ)^2/T m ≤ r → ¬NoIdentity m r := by sorry

/-- Every threshold squeezed between the Euclidean and algebraic ones has normalized deficit tending to one. -/
theorem limit {a : ℕ → ℕ} (lo : ∀ m, d m ≤ a m) (hi : ∀ m, a m ≤ D m) :
    Tendsto (measured a) atTop (𝓝 1) := by sorry

/-- The difference between algebraic and real thresholds is negligible on the leading deficit scale. -/
theorem gap_small :
    (fun m : ℕ => (gap m:ℝ)) =o[atTop] (fun m : ℕ => (m:ℝ)^2/T m) := by sorry

end MultiplicationBudget.SharpLimits

namespace MultiplicationBudget.KhanSieve
open AlgebraicBoundary
variable {m r : ℕ}

/-- At budgets at least ten, every degree at or above the displayed bound has a nonzero rational equation on the Euclidean closure. -/
theorem closed_identity (hm : 10 ≤ m) (hr : m*(m-1) ≤ r) :
    ∃ q : MvPolynomial (Fin (r+1)) ℚ, q ≠ 0 ∧
      ∀ v ∈ closure (exactOutputs m r), MvPolynomial.aeval v q = 0 := by sorry

/-- In the same range the closure has empty interior. -/
theorem nowhere_dense (hm : 10 ≤ m) (hr : m*(m-1) ≤ r) :
    interior (closure (exactOutputs m r)) = ∅ := by sorry

/-- Each algebraically independent coefficient vector is separated from all exact outputs by a positive distance. -/
theorem independent_separation (hm : 10 ≤ m) (hr : m*(m-1) ≤ r)
    {v : Fin (r+1) → ℝ} (hi : AlgebraicIndependent ℚ v) :
    v (Fin.last r) ≠ 0 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ exactOutputs m r, ε ≤ dist v w := by sorry

end MultiplicationBudget.KhanSieve
