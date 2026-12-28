module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-!
# Fixed programs for the sign approximation problem

Chapter 10 of Structural Competition in Computation, second edition.
We charge products and allow linear combinations for free. Each test
uses both signs at absolute inputs in the interval from the gap to one.
For any nonempty set of admissible positive gaps, the best worst
absolute error with one fixed program equals the supremum of the
separate infima. This differs from tracking the optimum at each gap.
At budget four we also consider a single component of the robust
locus of the specified universal presentation and its open lifts.
The coefficients within that component may vary with the target.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace SignBudget
open Set Polynomial

abbrev Poly := ℝ[X]
abbrev Pool := Submodule ℝ Poly

/-- The span after one possibly redundant product. -/
def step (S : Pool) (f g : Poly) : Pool := S ⊔ Submodule.span ℝ {f * g}

/-- A straight-line program. Each charged line multiplies two elements
of the existing real span. Padding with zero products is allowed. -/
inductive Built : ℕ → Pool → Prop where
  | start : Built 0 (degreeLE ℝ 1)
  | gate {m : ℕ} {S : Pool} {f g : Poly} :
      Built m S → f ∈ S → g ∈ S → Built (m+1) (step S f g)

def Feasible (m : ℕ) (p : Poly) : Prop := ∃ S, Built m S ∧ p ∈ S

/-- A uniform upper bound on both intervals, parametrized by |x|. -/
def Fits (p : Poly) (δ ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ x ∈ Icc δ 1, |p.eval x - 1| ≤ ε ∧ |p.eval (-x) + 1| ≤ ε

def errors (m : ℕ) (δ : ℝ) : Set ℝ := {ε | ∃ p, Feasible m p ∧ Fits p δ ε}

def E (m : ℕ) (δ : ℝ) := sInf (errors m δ)

end SignBudget

namespace SignBudget.MF01
open Set Polynomial

def band (δ : ℝ) := Icc (-1) (-δ) ∪ Icc δ 1

def sgn (x : ℝ) : ℝ := if x < 0 then -1 else if x = 0 then 0 else 1

def deviations (p : Poly) (δ : ℝ) :=
  (fun x => |p.eval x - sgn x|) '' band δ

def worst (p : Poly) (δ : ℝ) := sSup (deviations p δ)

def optimal (m : ℕ) (δ : ℝ) := sInf (Set.image (fun p => worst p δ) {p | Feasible m p})

end SignBudget.MF01

namespace SignBudget.Pencil
open Polynomial Finset

def width (m : ℕ) : ℕ := (2*m+1)*(m+2)

namespace Compiler

variable {R T : Type} [CommRing R] [CommRing T]

def line (j : ℕ) (w a : ℕ → R) : R :=
  ∑ i ∈ range (j+2), a i * w i

def wire (x : R) (c : ℕ → ℕ → R) : ℕ → ℕ → R
  | 0 => fun i => if i = 0 then 1 else x
  | j+1 => fun i => if i = j+2 then
      line j (wire x c j) (c (2*j)) * line j (wire x c j) (c (2*j+1))
    else wire x c j i

def readout (x : R) (c : ℕ → ℕ → R) (m : ℕ) : R :=
  line m (wire x c m) (c (2*m))

def slots (m : ℕ) (z : Fin (width m) → R) (j i : ℕ) : R :=
  if h : (m+2)*j+i < width m then z ⟨_,h⟩ else 0

def row (a : ℕ → ℝ) (i : ℕ) : Poly := C (a i)

def weights (c : ℕ → ℕ → ℝ) (j : ℕ) := row (c j)

end Compiler

end SignBudget.Pencil

namespace SignBudget.Stretch
open Set Polynomial

/-- Changing the tested interval admits a quantitative estimate uniform over polynomials of bounded degree. -/
theorem expand_fits {m : ℕ} {P : Poly} {a b ε : ℝ}
    (ha : 0 < a) (hab : a ≤ b)
    (hp : P.natDegree ≤ 2^m) (he : 0 < ε) (hf : Fits P (1-a) ε) :
    Fits P (1-b) ((b/a)^(2*(2^m)^2 : ℕ)*ε) := by sorry

end SignBudget.Stretch

namespace SignCompetition
open Set Polynomial SignBudget SignBudget.Pencil SignBudget.Pencil.Compiler

abbrev Params (m : ℕ) := Fin (width m) → ℝ

def program (m : ℕ) (z : Params m) : Poly :=
  readout X (weights (slots m z)) m

/-- A real parameter vector gives an admissible program. -/
theorem program_feasible (m : ℕ) (z : Params m) : Feasible m (program m z) := by sorry

/-- Every feasible output is represented with this fixed parameter layout. -/
theorem compile {m : ℕ} {p : Poly} (hp : Feasible m p) :
    ∃ z : Params m, program m z = p := by sorry

/-- Coordinates on the **actual** two intervals, with the two one-sided
values retained separately at the limiting gap zero. -/
abbrev Trace (a : ℝ) := C(Icc a 1, ℝ × ℝ)

def view (a : ℝ) (p : Poly) : Trace a :=
  ⟨fun x => (p.eval x.val, p.eval (-x.val)),
    (p.continuous.comp continuous_subtypeVal).prodMk
      (p.continuous.comp continuous_subtypeVal.neg)⟩

def goal (a : ℝ) : Trace a := ContinuousMap.const _ (1, -1)

def output (m : ℕ) (a : ℝ) (z : Params m) := view a (program m z)

structure Gaps (D : Set ℝ) : Prop where
  ne : D.Nonempty
  valid : D ⊆ Ioo (0 : ℝ) 1

variable {m : ℕ} {D : Set ℝ} {A : Set (Params m)} {ε η : ℝ}

def value (A : Set (Params m)) (δ : ℝ) :=
  Metric.infDist (goal δ) (output m δ '' A)

def fixedBounds (D : Set ℝ) (A : Set (Params m)) : Set ℝ :=
  {r | ∃ z ∈ A, ∀ δ ∈ D, Fits (program m z) δ r}

/-- Feasibility for each gap separately gives a single program at the infimum gap with any strictly larger error bound. -/
theorem freeze (h : Gaps D)
    (ha : ∀ δ ∈ D, ∃ z ∈ A, Fits (program m z) δ ε) (hη : ε < η) :
    ∃ z ∈ A, Fits (program m z) (sInf D) η := by sorry

/-- The supremum over gaps is evaluated at their infimum, which need not be in the family. -/
theorem worst_gap (h : Gaps D) (hn : A.Nonempty) :
    sSup (value A '' D) = value A (sInf D) := by sorry

/-- One fixed program for a family of gaps has the same infimal worst error as allowing separate programs, even in any nonempty subclass. -/
theorem minimax (h : Gaps D) (hn : A.Nonempty) :
    sInf (fixedBounds D A) = sSup (value A '' D) := by sorry

/-- The minimax identity and the endpoint formula for the original polynomial sign objective. -/
theorem original_minimax (m : ℕ) (h : Gaps D) :
    sInf (fixedBounds D (univ : Set (Params m))) = sSup (MF01.optimal m '' D) ∧
    sSup (MF01.optimal m '' D) = E m (sInf D) := by sorry

/-- For all positive gaps below one the minimax value is one, and it is attainable. -/
theorem full_interval (m : ℕ) :
    sSup (MF01.optimal m '' Ioo (0 : ℝ) 1) = 1 ∧
    ∃ z : Params m, ∀ δ ∈ Ioo (0 : ℝ) 1, Fits (program m z) δ 1 := by sorry

end SignCompetition

namespace SignCompetition.Zero
open Set SignBudget

/-- At zero product budget the optimal error is explicit. -/
theorem error {δ : ℝ} (hd : 0 < δ) (h1 : δ < 1) : E 0 δ = (1-δ)/(1+δ) := by sorry

/-- With the affine weights fixed the least uniform excess over the individual optimal errors is one eighth. -/
theorem fixed_excess :
    IsLeast {B : ℝ | ∃ z : Params 0, ∀ δ ∈ Ioo (0:ℝ) 1,
      Fits (program 0 z) δ (E 0 δ + B)} (1/8) := by sorry

end SignCompetition.Zero

namespace StructureCompetition
open Set

variable {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]

/-- Pointwise openness of `f : P → X` into `L = closure (Set.range f)`:
every neighborhood of `p` maps onto a relative neighborhood of `f p` in `L`. -/
def IsOpenAtInTarget (f : P → X) (p : P) : Prop :=
  ∀ U ∈ nhds p, f '' U ∈ nhdsWithin (f p) (closure (Set.range f))

/-- The open locus `O_f = {p | f is open at p}`. -/
def openLocus (f : P → X) : Set P :=
  { p | IsOpenAtInTarget f p }

/-- The robust open locus `R_f = interior O_f`. -/
def robustLocus (f : P → X) : Set P :=
  interior (openLocus f)

/-- The map `f` restricted to `U ⊆ P` and codomain-restricted to `L = closure (Set.range f)`. -/
def restrictToTarget (f : P → X) (U : Set P) (p : U) : closure (Set.range f) :=
  ⟨f p.1, subset_closure (Set.mem_range_self p.1)⟩

/-- Connected component of `R_f` indexed by `c : ConnectedComponents (robustLocus f)`,
viewed as a subset of `P`. -/
def componentSet (f : P → X) (c : ConnectedComponents (robustLocus f)) : Set P :=
  { p | ∃ hp : p ∈ robustLocus f, ConnectedComponents.mk ⟨p, hp⟩ = c }

/-- The stable core `M` of `f`: the union of all subsets `S ⊆ P` on which
`restrictToTarget f S` is an open map into `L = closure (Set.range f)`. -/
def stableCore (f : P → X) : Set P :=
  ⋃ (S : Set P) (_ : IsOpenMap (restrictToTarget f S)), S

/-- The universal realizing presentation space `Q = (P × {0}) ∪ (M × (0, 1])` from
Theorem 1 of `STABLE-CORE.md`. -/
def universalSpace (f : P → X) : Set (P × ℝ) :=
  (Set.univ ×ˢ ({0} : Set ℝ)) ∪ (stableCore f ×ˢ Set.Ioc (0 : ℝ) 1)

/-- The canonical projection `q : Q → P`, `q(p, t) = p`. -/
def universalProj (f : P → X) (x : universalSpace f) : P :=
  x.1.1

end StructureCompetition

namespace SignCompetition.Four
open Set SignBudget StructureCompetition

def Tracks (A : Set (Params 4)) : Prop :=
  ∀ p, Feasible 4 p → ∀ η : ℝ, 0 < η →
    ∃ z ∈ A, ∀ δ ∈ Ioo (0 : ℝ) 1,
      |MF01.worst p δ - MF01.worst (program 4 z) δ| < η

abbrev full := output 4 0

abbrev liftProj := universalProj full

/-- One robust component in the universal presentation tracks full error profiles uniformly across all gaps. -/
theorem robust_tracks :
    ∃ c : ConnectedComponents (robustLocus (full ∘ liftProj)),
      Tracks (liftProj '' componentSet (full ∘ liftProj) c) := by sorry

/-- For every continuous open surjection with connected fibers onto this presentation, one component tracks the profiles and attains the right infimum at every gap. -/
theorem robust_all_gaps {Q : Type*} [TopologicalSpace Q] (q : Q → universalSpace full)
    (hc : Continuous q) (ho : IsOpenMap q) (hs : Function.Surjective q)
    (hf : ∀ x, IsConnected (q ⁻¹' {x})) :
    ∃ c : ConnectedComponents (robustLocus ((full ∘ liftProj) ∘ q)),
      let A := (liftProj ∘ q) '' componentSet ((full ∘ liftProj) ∘ q) c
      Tracks A ∧ (∀ δ ∈ Ioo (0 : ℝ) 1, value A δ = MF01.optimal 4 δ) ∧
      (∀ δ ∈ Ioo (0 : ℝ) 1, ∀ ε > E 4 δ, ∃ z ∈ A, MF01.worst (program 4 z) δ < ε) := by sorry

end SignCompetition.Four
