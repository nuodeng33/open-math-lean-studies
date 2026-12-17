module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NthRewrite
public import Mathlib.Tactic.Ring

@[expose] public section

namespace MAIS.O6Noncancelling
noncomputable section
variable {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]

def target (i j c : G) : ℝ := if i + j = c then 1 else 0
end
end MAIS.O6Noncancelling

namespace MAIS.O6
noncomputable section
open MAIS.O6Noncancelling MeasureTheory Filter Metric Topology Set Real Matrix
open scoped BigOperators NNReal ENNReal

section
variable {p : ℕ} {J : Type}

abbrev Lookup (p : ℕ) := Fin p → ℝ
abbrev Params (J : Type) (p : ℕ) := J → Lookup p × Lookup p × Lookup p
abbrev Output (p : ℕ) := Fin p → Fin p → Fin p → ℝ
def hidden (w : Params J p) (j : J) (a b : Fin p) := ((w j).1 a + (w j).2.1 b)^2
def contribution (w : Params J p) (j : J) (a b c : Fin p) :=
  hidden w j a b * (w j).2.2 c
def output [Fintype J] (w : Params J p) : Output p := fun a b c => ∑ j, contribution w j a b c

def normSq [Fintype J] (w : Params J p) :=
  ∑ j, ∑ a, ((w j).1 a ^ 2 + (w j).2.1 a ^ 2 + (w j).2.2 a ^ 2)

def phase (p k : ℕ) := 2 * π / p * k
def C (k : ℕ) (x : Fin p) := cos (phase p k * x.val)
def S (k : ℕ) (x : Fin p) := sin (phase p k * x.val)

def harmonic (k : ℕ) (f : Lookup p) :=
  ∃ a b c : ℝ, ∀ x : Fin p, f x = a + b*C k x + c*S k x

def singleFrequency (w : Params J p) (j : J) :=
  ∃ k : ℕ, k ≤ (p-1)/2 ∧ harmonic k (w j).1 ∧ harmonic k (w j).2.1

def active (w : Params J p) (j : J) :=
  ∃ a b c, contribution w j a b c ≠ 0

def noncancelling (w : Params J p) :=
  ∀ L : Finset J, L.Nonempty → ∃ a b c, ∑ j ∈ L, contribution w j a b c ≠ 0

def distinctRays (w : Params J p) :=
  ∀ i j : J, ∀ r : ℝ, (∀ a b, hidden w i a b = r * hidden w j a b) → i=j

abbrev FourierSlots (p : ℕ) := Unit ⊕ Fin ((p-1)/2) × Fin 4

def fourier (p : ℕ) : Params (FourierSlots p) p
  | .inl _ => (fun _ => 1/2, fun _ => 1/2, fun z =>
      1/p - 2/p * ∑ n : Fin ((p-1)/2), (C (n.val+1) z + S (n.val+1) z))
  | .inr (n,i) =>
    let k := n.val+1
    ![(C k,C k,fun z => C k z / p),
      (S k,fun z => -S k z,fun z => C k z / p),
      (S k,C k,fun z => S k z / p),
      (C k,S k,fun z => S k z / p)] i

def radius (p : ℕ) := 1 + √(normSq (fourier p))
end

section
variable {p : ℕ} {J : Type} [Fintype J]

def sumSquares (z : Output p) := ∑ a, ∑ b, ∑ c, (z a b c)^2

def loss [NeZero p] (w : Params J p) :=
  sumSquares (output w - target) / (((2 : ℕ) : ℝ) * (p:ℝ)^2)
end

section
variable {p : ℕ} {J : Type} [Fintype J] [NeZero p]
variable (μ : Measure (Params J p))

def sublevel (V : Set (Params J p)) (ε : ℝ) := {x ∈ V | loss x < ε}
end

section
variable {p : ℕ} [NeZero p] {J : Type} [Fintype J]
variable (μ : Measure (Params J p))

def localPowers (x : Params J p) : Set ℝ :=
  {a | ∃ R : ℝ, 0 < R ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
    (μ (sublevel (ball x R) ε)).toReal ≤ C * ε^a}

def learningCoefficient (x : Params J p) : ℝ := sSup (localPowers μ x)

def powerLog (x : Params J p) (a : ℝ) (m : ℕ) :=
  ∃ U ∈ 𝓝 x, ∀ V ∈ 𝓝 x, V ⊆ U → ∃ l u : ℝ, 0 < l ∧ 0 < u ∧
    ∀ᶠ ε in 𝓝[>] (0:ℝ),
      l * ε^a * |log ε|^m ≤ (μ (sublevel V ε)).toReal ∧
      (μ (sublevel V ε)).toReal ≤ u * ε^a * |log ε|^m
end

section
variable {p : ℕ} {J : Type} [Fintype J] [NeZero p]
variable (μ : Measure (Params J p))

def unitMultiplicity (w : Params J p) (a : ℝ) :=
  ∃ U ∈ 𝓝 w, ∀ V ∈ 𝓝 w, V ⊆ U →
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      l * ε^a ≤ (μ (sublevel V ε)).toReal ∧ (μ (sublevel V ε)).toReal ≤ u * ε^a

end

section
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem hermitian_gram (A : Matrix I I ℝ) : (Aᵀ * A).IsHermitian := by
  unfold Matrix.IsHermitian
  simp

def singular (A : Matrix I I ℝ) (i : Fin (Fintype.card I)) :=
  Real.sqrt ((hermitian_gram A).eigenvalues₀ i)
end

section
variable {p : ℕ}

abbrev Table (p : ℕ) := Matrix (Fin p) (Fin p) ℝ

abbrev Inputs (p : ℕ) := Fin p ⊕ Fin p

def slice (E : Table p) : Matrix (Inputs p) (Inputs p) ℝ :=
  fromBlocks (diagonal fun i => ∑ j, E i j) E Eᵀ (diagonal fun j => ∑ i, E i j)

def fro (E : Table p) := Real.sqrt (∑ i, ∑ j, E i j ^ 2)

def axes (p : ℕ) : Set (Table p) :=
  {V | ∃ i j, ∀ k l, k ≠ i ∨ l ≠ j → V k l = 0}

def axisDistance (E : Table p) := sInf ((fun V => fro (E - V)) '' axes p)

theorem inputs_size (hp : 0 < p) : 2 ≤ Fintype.card (Inputs p) := by
  simpa only [Inputs, Fintype.card_sum, Fintype.card_fin] using
    (Nat.add_le_add (Nat.succ_le_of_lt hp) (Nat.succ_le_of_lt hp))

theorem inputs_at_zero {p : ℕ} (hp : 0 < p) : 0 < Fintype.card (Inputs p) :=
  lt_of_lt_of_le (Nat.zero_lt_succ 1) (inputs_size hp)

theorem inputs_at_one {p : ℕ} (hp : 0 < p) : 1 < Fintype.card (Inputs p) :=
  lt_of_lt_of_le (Nat.lt_succ_self 1) (inputs_size hp)


theorem lemma_two (hp : 0 < p) : ∃ b : ℝ, 0 < b ∧ ∀ E : Table p,
    fro E / p ≤ singular (slice E) ⟨0, inputs_at_zero hp⟩ ∧
    b * axisDistance E ≤ singular (slice E) ⟨1, inputs_at_one hp⟩ := by
  sorry

theorem singular_bounds (hp : 0 < p) (E : Table p) :
    fro E / p ≤ singular (slice E) ⟨0, inputs_at_zero hp⟩ ∧
    (1 / ((p:ℝ)*(p+4))) * axisDistance E ≤
      singular (slice E) ⟨1, inputs_at_one hp⟩ := by
  sorry
end

section
variable {p H : ℕ} [NeZero p]

def fourierForced (p H : ℕ) [NeZero p] :=
  ∀ w : Params (Fin H) p, output w = target → √(normSq w) ≤ radius p →
    (∀ v : Params (Fin H) p, output v = target → √(normSq v) ≤ radius p →
      learningCoefficient volume w ≤ learningCoefficient volume v) →
    ∀ j, active w j → singleFrequency w j

theorem theorem_one (hp : 5 ≤ p) (ho : Odd p) (hH : p^3 ≤ H) :
    ∃ w : Params (Fin H) p, output w = target ∧ √(normSq w) < radius p ∧
      (∀ j, active w j ∧ ¬singleFrequency w j) ∧ distinctRays w ∧ noncancelling w ∧
      Function.Surjective (fderiv ℝ output w) ∧
      unitMultiplicity volume w ((p:ℝ)^3/2) ∧
      learningCoefficient volume w = (p:ℝ)^3/2 ∧
      ∀ v : Params (Fin H) p, output v = target →
        learningCoefficient volume w ≤ learningCoefficient volume v := by
  sorry

theorem paper_small_width (hp : 5 ≤ p) (ho : Odd p) (hH : p^2 ≤ H) :
    ∃ w : Params (Fin H) p, output w = target ∧ √(normSq w) < radius p ∧
      (∀ j, active w j ∧ ¬singleFrequency w j) ∧ distinctRays w ∧ noncancelling w ∧
      Function.Surjective (fderiv ℝ output w) := by
  sorry

theorem not_fourierForced (hp : 5 ≤ p) (ho : Odd p) (hH : p^3 ≤ H) :
    ¬ fourierForced p H := by
  sorry
end

section
variable {p : ℕ} [NeZero p] {J : Type} [Fintype J]
variable (μ : Measure (Params J p)) [hμ : μ.IsAddHaarMeasure]
variable {x : Params J p}
include hμ

theorem all_fits_lower (hH : p^3 ≤ Fintype.card J) (hx : output x = target) :
    (p:ℝ)^3/2 ≤ learningCoefficient μ x := by
  sorry

theorem coefficient_of_powerLog {a : ℝ} {m : ℕ} (h : powerLog μ x a m) :
    learningCoefficient μ x = a := by
  sorry

theorem learningCoefficient_cut (hx : output x = target) {a : ℝ} :
    a < learningCoefficient μ x ↔
    ∃ r : ℝ, 0 < r ∧ ∃ b : ℝ, a < b ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      μ (ball x r ∩ {w | loss w ≤ ε}) < ENNReal.ofReal (ε^b) := by
  sorry
end

end
end MAIS.O6
