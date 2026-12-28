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
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Topology.Algebra.Order.Polynomial
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Data.Fin.Tuple.Sort
/-!
# Sign approximation, seven markings and ordinary degree-44 targets

Selected results from Chapter 10 of *Structural Competition in Computation*,
second edition, by Minrui Xu and Zemao Wang. Products cost one, and real
linear combinations are free. A fixed program and a fixed component with
adjustable weights have different optimization problems.

For each marked example one neighborhood in ordinary coefficients works for
all 21 pairs. The second local count fixes the two boxes, weight bound and
radius before choosing an open set of directions for each inner count.
The outer count is always ten. These local statements do not settle global
same-degree density. The separate sixteen-region result is outside this scope.

Local numeral lemmas preserve instances from the original source modules.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4000000

namespace SignBudget
open Set Polynomial
abbrev Poly := ℝ[X]
abbrev Pool := Submodule ℝ Poly
def step (S : Pool) (f g : Poly) : Pool := S ⊔ Submodule.span ℝ {f * g}
inductive Built : ℕ → Pool → Prop where
  | start : Built 0 (degreeLE ℝ 1)
  | gate {m : ℕ} {S : Pool} {f g : Poly} :
      Built m S → f ∈ S → g ∈ S → Built (m+1) (step S f g)
def Feasible (m : ℕ) (p : Poly) : Prop := ∃ S, Built m S ∧ p ∈ S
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
def IsOpenAtInTarget (f : P → X) (p : P) : Prop :=
  ∀ U ∈ nhds p, f '' U ∈ nhdsWithin (f p) (closure (Set.range f))
def openLocus (f : P → X) : Set P :=
  { p | IsOpenAtInTarget f p }
def robustLocus (f : P → X) : Set P :=
  interior (openLocus f)
def restrictToTarget (f : P → X) (U : Set P) (p : U) : closure (Set.range f) :=
  ⟨f p.1, subset_closure (Set.mem_range_self p.1)⟩
def componentSet (f : P → X) (c : ConnectedComponents (robustLocus f)) : Set P :=
  { p | ∃ hp : p ∈ robustLocus f, ConnectedComponents.mk ⟨p, hp⟩ = c }
def stableCore (f : P → X) : Set P :=
  ⋃ (S : Set P) (_ : IsOpenMap (restrictToTarget f S)), S
def universalSpace (f : P → X) : Set (P × ℝ) :=
  (Set.univ ×ˢ ({0} : Set ℝ)) ∪ (stableCore f ×ˢ Set.Ioc (0 : ℝ) 1)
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
/-- Under these open lifts, one component tracks profiles and preserves all gapwise infima. -/
theorem robust_all_gaps {Q : Type*} [TopologicalSpace Q] (q : Q → universalSpace full)
    (hc : Continuous q) (ho : IsOpenMap q) (hs : Function.Surjective q)
    (hf : ∀ x, IsConnected (q ⁻¹' {x})) :
    ∃ c : ConnectedComponents (robustLocus ((full ∘ liftProj) ∘ q)),
      let A := (liftProj ∘ q) '' componentSet ((full ∘ liftProj) ∘ q) c
      Tracks A ∧ (∀ δ ∈ Ioo (0 : ℝ) 1, value A δ = MF01.optimal 4 δ) ∧
      (∀ δ ∈ Ioo (0 : ℝ) 1, ∀ ε > E 4 δ, ∃ z ∈ A, MF01.worst (program 4 z) δ < ε) := by sorry
end SignCompetition.Four

/-! ## Marked pairs and their common ordinary neighborhoods -/
open scoped Polynomial
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
abbrev Reg := Submodule ℝ ℝ[X]
abbrev augment (V : Reg) (p : ℝ[X]) : Reg := V ⊔ ℝ ∙ p
abbrev initial : Reg := augment (ℝ ∙ (1 : ℝ[X])) X
inductive Program (U : Reg) : ℕ → Reg → Prop
  | start : Program U 0 U
  | gate {n : ℕ} {V : Reg} {p q : ℝ[X]} :
      Program U n V → p ∈ V → q ∈ V → Program U (n+1) (augment V (p*q))
structure Prefix where
  d : ℝ
  e : ℝ
  h6 : ℝ
  h5 : ℝ
  h4 : ℝ
  h3 : ℝ
  h2 : ℝ
  h1 : ℝ
def quartic (a b : ℝ) : ℝ[X] := X^4 + (C a * X^2 + C b * X)
def Prefix.L (P : Prefix) := quartic P.d P.e
def Prefix.H (P : Prefix) : ℝ[X] :=
  X^8 + (C P.h6 * X^6 + C P.h5 * X^5 + C P.h4 * X^4 +
    C P.h3 * X^3 + C P.h2 * X^2 + C P.h1 * X)
def Prefix.T (P : Prefix) := P.H * P.L
abbrev first : Reg := augment initial (X^2)
abbrev early : Reg := augment first (X^4)
abbrev Prefix.U (P : Prefix) : Reg := augment early P.H
abbrev Prefix.V (P : Prefix) : Reg := augment P.U P.T
def oneProduct (V : Reg) (p : ℝ[X]) : Prop := ∃ f ∈ V, ∃ g ∈ V, p - f*g ∈ V
def Prefix.low (P : Prefix) (c d e : ℝ) : ℝ[X] :=
  C c * (P.L * X^2) + C d * (P.L * X) + C e * X^3
structure Quad where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
structure Rows where
  p : ℝ
  i : ℝ
  j : ℝ
  x : ℝ
  y : ℝ
  z : ℝ
def polar (u v h : ℝ) (A B : Quad) : Rows :=
  ⟨A.a*B.a,A.a*B.c+B.a*A.c,A.a*B.d+B.a*A.d,
   A.b*B.c+B.b*A.c-u*A.b*B.b,A.b*B.d+B.b*A.d-v*A.b*B.b,
   A.c*B.d+B.c*A.d-h*A.b*B.b⟩
@[local instance 2001] theorem Prefix.u._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
def Prefix.u (P : Prefix) := P.h6 - 2*P.d
def Prefix.v (P : Prefix) := P.h5 - 2*P.e
def Prefix.h (P : Prefix) := P.h3 - 2*P.d*P.e - P.u*P.e - P.v*P.d
def Prefix.operand (P : Prefix) (A : Quad) : ℝ[X] :=
  C A.a * P.H + C A.b * P.L + C A.c * X^2 + C A.d * X
def Prefix.rows (P : Prefix) (K : Rows) : ℝ[X] :=
  C K.p * P.H^2 + C K.i * (P.H * X^2) + C K.j * (P.H * X) + P.low K.x K.y K.z
structure BasisData where
  s : ℝ
  t : ℝ
  k : ℝ
  j : ℝ
  u : ℝ
  v : ℝ
  w : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
def BasisData.octic (D : BasisData) : ℝ[X] :=
  X^8+C D.u*X^6+C D.v*X^5+C D.w*X^3
def BasisData.twelve (D : BasisData) : ℝ[X] :=
  X^12+C D.s*X^10+C D.t*X^9+C D.k*X^7+C D.a*X^6+C D.b*X^5+C D.c*X^3
def Rows.combine (m n : Rows) (a b : ℝ) : Rows :=
  ⟨a*m.p+b*n.p,a*m.i+b*n.i,a*m.j+b*n.j,
    a*m.x+b*n.x,a*m.y+b*n.y,a*m.z+b*n.z⟩
def productRows (P : Prefix) (u v : Quad) := polar P.u P.v P.h u v
def Prefix.table (P : Prefix) : BasisData :=
  let r := P.h4+P.h6*P.d
  ⟨P.h6+P.d,P.h5+P.e,P.h3+P.h6*P.e+P.h5*P.d,0,P.h6,P.h5,P.h3,
    P.h2+P.h4*P.d+P.h5*P.e-r*P.h6,
    P.h1+P.h3*P.d+P.h4*P.e-r*P.h5,
    P.h1*P.d+P.h2*P.e-r*P.h3⟩
end StructureCompetition.PencilSelection

namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology StructureCompetition.PencilSelection
def sqRows (P : Prefix) (q : Quad) : Rows := polar P.u P.v P.h q q
def quotientValue (P : Prefix) (a : Quad) (m : Rows) :=
  P.T^2+P.T*P.operand a+P.rows m
@[local instance 2002] theorem squareTest._proof_1 : Nat.AtLeastTwo (3 + 1) := Nat.instAtLeastTwoHAddOfNat 3
def squareTest (P : Prefix) (a : Quad) (m : Rows) :=
  (sqRows P a).combine m 1 (-4)
def fromSquare (P : Prefix) (a : Quad) (r : Rows) :=
  (sqRows P a).combine r (1/4) (-1/4)
@[local instance 2003] theorem oldValue._proof_1 : @NeZero ℕ (@Zero.ofOfNat0 ℕ (instOfNatNat (nat_lit 0))) (5 + 1) := Nat.instNeZeroSucc
@[local instance 2003] theorem readQuad._proof_1 : @NeZero ℕ (@Zero.ofOfNat0 ℕ (instOfNatNat (nat_lit 0))) (3 + 1) := Nat.instNeZeroSucc
abbrev Six := Fin 6 → ℝ
abbrev Four := Fin 4 → ℝ
def oldVector (z : ℝ[X]) : Six :=
  ![z.coeff 0,z.coeff 1,z.coeff 2,z.coeff 4,z.coeff 8,z.coeff 12]
def oldValue (P : Prefix) (v : Six) :=
  C (v 3)*X^4+C (v 2)*X^2+C (v 1)*X+C (v 0)+
    C (v 4)*P.table.octic+C (v 5)*P.table.twelve
def quadVector (a : Quad) : Four := ![a.a,a.b,a.c,a.d]
def readQuad (x : Four) : Quad := ⟨x 0,x 1,x 2,x 3⟩
def rowsVector (r : Rows) : Six := ![r.p,r.i,r.j,r.x,r.y,r.z]
def readRows (x : Six) : Rows := ⟨x 0,x 1,x 2,x 3,x 4,x 5⟩
abbrev Coords := Four × Six × Six
def assembly (P : Prefix) (c : Coords) :=
  quotientValue P (readQuad c.1) (readRows c.2.1) + oldValue P c.2.2
def frame (P : Prefix) (c : Coords) :=
  P.T*P.operand (readQuad c.1) + P.rows (readRows c.2.1) + oldValue P c.2.2
def readSquare (P : Prefix) (c : Coords) :=
  squareTest P (readQuad c.1) (readRows c.2.1)
abbrev Axes := ℝ × ℝ × ℝ
abbrev Panel := Axes × Six × Six × Six
def axes (P : Prefix) : Axes := (P.u,P.v,P.h)
def arcRows (z : Panel) (t : ℝ) := z.2.1+t • z.2.2.1+t^2 • z.2.2.2
end StructureCompetition.SignedGluing

namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology PencilSelection SignedGluing
def Q (s : Axes) (z : Quad) := rowsVector (polar s.1 s.2.1 s.2.2 z z)
def cross (s : Axes) (z d : Quad) := rowsVector (polar s.1 s.2.1 s.2.2 z d)
structure Curve where
  axes : Axes
  base : Six
  step : Six
  W : Quad
def Curve.panel (y : Curve) : Panel := (y.axes,y.base,y.step,Q y.axes y.W)
def Curve.atRow (y : Curve) (t : ℝ) := arcRows y.panel t
@[local instance 2004] theorem dD._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
def tangent (s : Axes) (z d : Quad) := (2:ℝ) • cross s z d
@[local instance 2005] theorem Data.curve._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
@[local instance 2005] theorem Data.curve._proof_2 : Nat.AtLeastTwo (3 + 1) := Nat.instAtLeastTwoHAddOfNat 3
@[local instance 2005] theorem Data.w._proof_1 : @NeZero ℕ (@Zero.ofOfNat0 ℕ (instOfNatNat (nat_lit 0))) (2 + 1) := Nat.instNeZeroSucc
abbrev Three := Fin 3 → ℝ
structure Data where
  P : Prefix
  a : Coords
  W : Three
  N : Six
  oldG : Six
  oldY : Six
def Data.w (d : Data) : Quad := ⟨1,d.W 0,d.W 1,d.W 2⟩
def Data.b (d : Data) : Coords := (quadVector d.w,d.N,d.oldG)
def Data.F (d : Data) := assembly d.P d.a
def Data.G (d : Data) := frame d.P d.b
def Data.Y (d : Data) := d.F*d.G+oldValue d.P d.oldY
def Data.curve (d : Data) : Curve :=
  ⟨axes d.P,rowsVector (readSquare d.P d.a),
    rowsVector ((productRows d.P (readQuad d.a.1) d.w).combine (readRows d.N) 2 (-4)),d.w⟩
def Data.target (d : Data) : Option ℝ → ℝ[X]
  | none => d.G
  | some x => d.F + C x*d.G
def Data.actual (d : Data) := {p | oneProduct d.P.V (d.target p)}
def oriented (z : Quad) :=
  0 < z.a ∨ z.a = 0 ∧ (0 < z.b ∨ z.b = 0 ∧ (0 < z.c ∨ z.c = 0 ∧ 0 ≤ z.d))
abbrev Marking := Option ℝ × Quad
def Curve.accepts (y : Curve) : Option ℝ → Quad → Prop
  | none, d => y.step = tangent y.axes y.W d
  | some t, z => y.atRow t = Q y.axes z ∧ oriented z
def Curve.markings (y : Curve) : Set Marking := {m | y.accepts m.1 m.2}
abbrev Point := ℝ × Four
abbrev Layers := Six × Six
def side (m : Marking) : Bool := m.1.isNone
def loc (m : Marking) : Point := (m.1.getD 0,quadVector m.2)
def leftWeight (b : Bool) (x : Point) := if b then x.1 else 1
def rightWeight (b : Bool) (x : Point) := if b then 1 else x.1
def incidence (s : Axes) (W : Quad) (b : Bool) (x : Point) : Six :=
  if b then tangent s W (readQuad x.2) + x.1 • Q s (readQuad x.2)
  else Q s (readQuad x.2) - x.1^2 • Q s W
def separation (b c : Bool) (x z : Point) :=
  leftWeight b x * rightWeight c z - leftWeight c z * rightWeight b x
def interpolate (b c : Bool) (x z : Point) (p q : Six) : Layers :=
  ((separation b c x z)⁻¹ • (rightWeight c z • p - rightWeight b x • q),
    (separation b c x z)⁻¹ • (leftWeight b x • q - leftWeight c z • p))
def solveLevels (s : Axes) (W : Quad) (b c : Bool) (x z : Point) :=
  interpolate b c x z (incidence s W b x) (incidence s W c z)
@[local instance 2006] theorem Data.fit._proof_1 : Nat.AtLeastTwo (3 + 1) := @Nat.instAtLeastTwoHAddOfNat 3 (@Nat.instNeZeroSucc 2)
@[local instance 2006] theorem perturb._proof_1 : @NeZero ℕ (@Zero.ofOfNat0 ℕ (instOfNatNat (nat_lit 0))) (7 + 1) := Nat.instNeZeroSucc
abbrev Background := (Fin 8 → ℝ) × Four × Three × Six × Six × Six
abbrev Source := Background × Point × Point
abbrev Target := Fin 43 → ℝ
def perturb (P : Prefix) (v : Fin 8 → ℝ) : Prefix :=
  ⟨P.d+v 0,P.e+v 1,P.h6+v 2,P.h5+v 3,P.h4+v 4,P.h3+v 5,P.h2+v 6,P.h1+v 7⟩
def Data.move (d : Data) (v : Background) : Data :=
  ⟨perturb d.P v.1,(d.a.1+v.2.1,d.a.2.1,d.a.2.2+v.2.2.2.1),
    d.W+v.2.2.1,d.N,d.oldG+v.2.2.2.2.1,d.oldY+v.2.2.2.2.2⟩
def Data.fit (d : Data) (t : Layers) : Data :=
  ⟨d.P,(d.a.1,d.a.2.1+(1/4 : ℝ) • (d.curve.base-t.1),d.a.2.2),d.W,
    d.N+(1/4 : ℝ) • (d.curve.step-t.2),d.oldG,d.oldY⟩
def Data.ordinary (d : Data) : Target := fun i => d.Y.coeff i
def Data.evaluateChart (d : Data) (b c : Bool) (u : Source) : Data :=
  let a := d.move u.1
  a.fit (solveLevels a.curve.axes a.curve.W b c u.2.1 u.2.2)
def Data.programMap (d : Data) (b c : Bool) (u : Source) : Target :=
  (d.evaluateChart b c u).ordinary
def centerPoint (m n : Marking) : Source := (0,loc m,loc n)
def Data.full (d : Data) (m n : Marking) :=
  m ∈ d.curve.markings ∧ n ∈ d.curve.markings ∧ m.1 ≠ n.1 ∧
  ∃ L : Source →L[ℝ] Target, HasFDerivAt (d.programMap (side m) (side n)) L (centerPoint m n) ∧
    Function.Injective L
def Data.members (d : Data) := {m | ∃ n, d.full m n ∨ d.full n m}
def Data.partners (d : Data) : Set (Set Marking) := {S | ∃ m n, d.full m n ∧ S = {m,n}}
/-- With nonzero prefix parameter h, at most seven full members and 21 pairs occur. -/
theorem Data.full_bounds (d : Data) (hh : d.P.h ≠ 0) :
    (d.actual.Finite → d.actual.ncard ≤ 7) ∧
    (d.curve.markings.Finite → d.curve.markings.ncard ≤ 7) ∧
    d.members.Finite ∧ d.members.ncard ≤ 7 ∧ d.partners.Finite ∧ d.partners.ncard ≤ 21 := by sorry
def Data.validChart (d : Data) (b c : Bool) (u : Source) :=
  separation b c u.2.1 u.2.2 ≠ 0 ∧ (d.move u.1).P.h ≠ 0
@[local instance 2007] theorem shift44._proof_2 : Nat.AtLeastTwo (43 + 1) := Nat.instAtLeastTwoHAddOfNat 43
@[local instance 2007] theorem shift44._proof_1 : @NeZero ℕ (@Zero.ofOfNat0 ℕ (instOfNatNat (nat_lit 0))) (44 + 1) := Nat.instNeZeroSucc
abbrev AllRows := Fin 45 → ℝ
def rows44 (p : ℝ[X]) : AllRows := fun i => p.coeff i
def shift44 (x : AllRows) := -(x 43/x 44)/44
@[local instance 2008] theorem Data.ambient._proof_1 : @NeZero ℕ (@Zero.ofOfNat0 ℕ (instOfNatNat (nat_lit 0))) (44 + 1) := Nat.instNeZeroSucc
def Data.ambient (d : Data) (m n : Marking) (f : AllRows → Source) (x : AllRows) :=
  x 44 ≠ 0 ∧ AnalyticAt ℝ f x ∧ d.validChart (side m) (side n) (f x) ∧
  ∀ p : ℝ[X], p.natDegree = 44 → rows44 p = x →
    taylor (-shift44 x) (C (x 44)*(d.evaluateChart (side m) (side n) (f x)).Y) = p ∧
      ∃ S, Program initial 7 S ∧ p ∈ S
end StructureCompetition.SevenMarks

namespace StructureCompetition.SevenMarks.Example
open Polynomial Submodule Module Filter Topology StructureCompetition.PencilSelection StructureCompetition.SignedGluing
@[local instance 2009] theorem p._proof_1 : Nat.AtLeastTwo (3 + 1) := Nat.instAtLeastTwoHAddOfNat 3
@[local instance 2009] theorem p._proof_2 : Nat.AtLeastTwo (4 + 1) := Nat.instAtLeastTwoHAddOfNat 4
@[local instance 2009] theorem change._proof_1 : Nat.AtLeastTwo (9 + 1) := Nat.instAtLeastTwoHAddOfNat 9
@[local instance 2009] theorem C₀._proof_2 : Nat.AtLeastTwo (35 + 1) := Nat.instAtLeastTwoHAddOfNat 35
@[local instance 2009] theorem C₀._proof_1 : Nat.AtLeastTwo (54 + 1) := Nat.instAtLeastTwoHAddOfNat 54
@[local instance 2009] theorem E₀._proof_1 : Nat.AtLeastTwo (72 + 1) := Nat.instAtLeastTwoHAddOfNat 72
@[local instance 2009] theorem E₀._proof_2 : Nat.AtLeastTwo (2334 + 1) := Nat.instAtLeastTwoHAddOfNat 2334
@[local instance 2009] theorem C₀._proof_4 : Nat.AtLeastTwo (11284 + 1) := Nat.instAtLeastTwoHAddOfNat 11284
@[local instance 2009] theorem C₀._proof_3 : Nat.AtLeastTwo (231457 + 1) := Nat.instAtLeastTwoHAddOfNat 231457
@[local instance 2009] theorem E₀._proof_3 : Nat.AtLeastTwo (251470 + 1) := Nat.instAtLeastTwoHAddOfNat 251470
def p (x : ℝ) := x^2 + 4/5*(x+1)
def change (b : Bool) : ℝ := if b then 1/10^14 else 0
def C₀ (b : Bool) (x : ℝ) := -55*p x/36 - change b*(231458+11285*x)
def E₀ (b : Bool) (x : ℝ) := -73*p x/36 + change b*(2335+251471*x)
@[local instance 2010] theorem basePrefix._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
@[local instance 2010] theorem crossF._proof_1 : Nat.AtLeastTwo (2 + 1) := Nat.instAtLeastTwoHAddOfNat 2
@[local instance 2010] theorem basePrefix._proof_3 : Nat.AtLeastTwo (3 + 1) := Nat.instAtLeastTwoHAddOfNat 3
@[local instance 2010] theorem fixed._proof_1 : Nat.AtLeastTwo (4 + 1) := Nat.instAtLeastTwoHAddOfNat 4
@[local instance 2010] theorem basePrefix._proof_2 : Nat.AtLeastTwo (5 + 1) := Nat.instAtLeastTwoHAddOfNat 5
@[local instance 2010] theorem shift._proof_2 : Nat.AtLeastTwo (8 + 1) := Nat.instAtLeastTwoHAddOfNat 8
@[local instance 2010] theorem crossG._proof_1 : Nat.AtLeastTwo (10 + 1) := Nat.instAtLeastTwoHAddOfNat 10
@[local instance 2010] theorem shift._proof_1 : Nat.AtLeastTwo (21 + 1) := Nat.instAtLeastTwoHAddOfNat 21
@[local instance 2010] theorem linear._proof_2 : Nat.AtLeastTwo (29 + 1) := Nat.instAtLeastTwoHAddOfNat 29
@[local instance 2010] theorem basePrefix._proof_4 : Nat.AtLeastTwo (34 + 1) := Nat.instAtLeastTwoHAddOfNat 34
@[local instance 2010] theorem linear._proof_1 : Nat.AtLeastTwo (72 + 1) := Nat.instAtLeastTwoHAddOfNat 72
@[local instance 2010] theorem shift._proof_3 : Nat.AtLeastTwo (11284 + 1) := Nat.instAtLeastTwoHAddOfNat 11284
@[local instance 2010] theorem linear._proof_3 : Nat.AtLeastTwo (251470 + 1) := Nat.instAtLeastTwoHAddOfNat 251470
def basePrefix : Prefix := ⟨2,2,6,6,-4,35/2,0,4⟩
def crossF : Quad := ⟨3,2,0,3⟩
def crossG : Quad := ⟨1,11/6,1,1⟩
def fixed (b : Bool) : Rows :=
  ⟨4/5,0,0,2*C₀ b 0,2*C₀ b 0,3*E₀ b 0/2⟩
def shift (b : Bool) := -22/9-2*change b*11285
def linear (b : Bool) : Rows :=
  ⟨4/5,4,4,shift b,shift b,-73/30 + 3*change b*251471/2⟩
def oldPart (a b c d e f : ℝ) : ℝ[X] :=
  C a*basePrefix.T + (C b*basePrefix.H + C c*basePrefix.L + C d*X^2 + C e*X) + C f
def sample (b : Bool) : Data where
  P := basePrefix
  a := (quadVector crossF,rowsVector (fromSquare basePrefix crossF (fixed b)),oldVector (oldPart 1 (-1) 4 (-2) 0 (-2)))
  W := ![11/6,1,1]
  N := rowsVector ((productRows basePrefix crossF crossG).combine (linear b) (1/2) (-1/4))
  oldG := oldVector (oldPart (-3) 0 4 (-2) 0 (-3))
  oldY := oldVector (oldPart (-3) 1 3 4 (-3) 1)
end StructureCompetition.SevenMarks.Example

namespace Chapter10.WeakJacobian.Paper.SquareChart
open Filter Topology StructureCompetition.SevenMarks
/-- For each configuration one open neighborhood of its ordinary coefficient vector works for all 21 pairs and their analytic local inverses. -/
theorem all_regular_pairs (b : Bool) :
    let d := Example.sample b
    d.members.ncard = 7 ∧ d.partners.ncard = 21 ∧
    ∃ (p q : d.partners → Marking) (G : d.partners → AllRows → Source) (U : Set AllRows),
      IsOpen U ∧ rows44 d.Y ∈ U ∧
      ∀ i, i.val = {p i,q i} ∧ d.full (p i) (q i) ∧
        G i (rows44 d.Y) = centerPoint (p i) (q i) ∧
        ∀ y ∈ U, d.ambient (p i) (q i) (G i) y := by sorry
end Chapter10.WeakJacobian.Paper.SquareChart

/-! ## Two boxes in the ordinary 45-dimensional coefficient space -/
namespace StructureCompetition.IsolatedGaps
open Polynomial Submodule Module PencilSelection
def make {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∑ i : Fin n, C (x i) * X^(i:ℕ)
def coordinates (n : ℕ) (p : ℝ[X]) (i : Fin n) := p.coeff i
lemma cube_surjective : Function.Surjective (fun x : ℝ => x^3) := by
  intro x
  rcases le_total 0 x with h|h
  · exact ⟨_,Real.rpow_inv_natCast_pow h (by decide : 3 ≠ 0)⟩
  have he := Real.rpow_inv_natCast_pow (neg_nonneg.mpr h) (by decide : 3 ≠ 0)
  exact ⟨-((-x)^((↑(3:ℕ):ℝ)⁻¹)),by dsimp only;rw [Odd.neg_pow (by decide : Odd 3),he,neg_neg]⟩
def cube : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective _ (Odd.strictMono_pow (by decide : Odd 3)) cube_surjective
def root3 (x : ℝ) := cube.symm x
end StructureCompetition.IsolatedGaps

namespace StructureCompetition.Physical45
open Polynomial IsolatedGaps Set Filter Topology Metric MeasureTheory
abbrev Ambient := Fin 45 → ℝ
abbrev Active := Fin 39 → ℝ
abbrev Cubic := Fin 10 → ℝ
def slot (i : Fin 39) : ℕ := if i.val = 0 then 3 else i.val+4
def quartic (a b c : ℝ) : ℝ[X] := X^4 + C a * X^2 + C b * X + C c
def row (t : ℝ[X]) (j : ℕ) : ℝ[X] := t^(j/4)*X^(j%4)
def readLin : ℝ[X] →ₗ[ℝ] Ambient where
  toFun := coordinates 45
  map_add' p q := by ext i;simp [coordinates]
  map_smul' k p := by ext i;simp [coordinates]
def rebuild (t : ℝ[X]) : Ambient →ₗ[ℝ] ℝ[X] where
  toFun u := ∑ i : Fin 45, u i • row t i
  map_add' u v := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' k u := by simp [Finset.smul_sum,smul_smul]
def frame (t : ℝ[X]) : Ambient →ₗ[ℝ] Ambient := readLin.comp (rebuild t)
/-- For each monic quartic of the stated shape, the 45 coefficient vectors of the quartic basis are linearly independent. -/
lemma frame_injective (a b c : ℝ) : Function.Injective (frame (quartic a b c)) := by sorry
def changeBasis (a b c : ℝ) : Ambient ≃ₗ[ℝ] Ambient :=
  LinearEquiv.ofBijective (frame (quartic a b c))
    ⟨frame_injective a b c,LinearMap.injective_iff_surjective.mp (frame_injective a b c)⟩
@[local instance 2000] theorem extract._proof_1 : RingHomCompTriple (RingHom.id ℝ) (RingHom.id ℝ) (RingHom.id ℝ) := RingHomCompTriple.ids
def extract (a b c : ℝ) : ℝ[X] →ₗ[ℝ] Ambient :=
  (changeBasis a b c).symm.toLinearMap.comp readLin
def entry (a b c : ℝ) (j : ℕ) : ℝ[X] →ₗ[ℝ] ℝ :=
  if h : j < 45 then (LinearMap.proj (R := ℝ) ⟨j,h⟩).comp (extract a b c) else 0
def active (a b c τ : ℝ) (p : ℝ[X]) : Active :=
  fun i => entry a b c (slot i) p / τ^(slot i % 4)
def inc (p : ℝ[X]) (u : ℝ) : ℝ[X] :=
  make (fun i : Fin 45 => ((hasseDeriv i.val p).divX).eval u)
structure Center where
  a : ℝ
  b : ℝ
  c : ℝ
  e₀ : ℝ
  e₁ : ℝ
  e₂ : ℝ
  e₄ : ℝ
@[local instance 2011] theorem shift._proof_1 : Nat.AtLeastTwo (43 + 1) := Nat.instAtLeastTwoHAddOfNat 43
@[local instance 2011] theorem lead._proof_1 : @NeZero ℕ (@Zero.ofOfNat0 ℕ (instOfNatNat (nat_lit 0))) (44 + 1) := Nat.instNeZeroSucc
def lead (P : Ambient) (r : ℝ) := 1+r*P 44
def shift (P : Ambient) (r : ℝ) := -P 43 / (44 * lead P r)
abbrev Data := Ambient × ℝ
@[local instance 2012] theorem read45._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
abbrev Coefficients := EuclideanSpace ℝ (Fin 45)
def read45 : Coefficients ≃L[ℝ] Ambient := PiLp.continuousLinearEquiv 2 ℝ _
@[local instance 2013] theorem read21._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
abbrev Factor := EuclideanSpace ℝ (Fin 21)
abbrev Shape := Fin 4 → ℝ
def read21 : Factor ≃L[ℝ] (Fin 21 → ℝ) := PiLp.continuousLinearEquiv 2 ℝ _
def factor (p : ℝ[X]) := read21.symm (coordinates 21 p)
lemma make21_add (x y : Fin 21 → ℝ) : make (x+y) = make x + make y := by
  simp [make,add_mul,Finset.sum_add_distrib]
lemma make21_smul (r : ℝ) (x : Fin 21 → ℝ) : make (r • x) = r • make x := by
  simp [make,smul_eq_C_mul,Finset.mul_sum,mul_assoc]
def build21 : (Fin 21 → ℝ) →ₗ[ℝ] ℝ[X] where
  toFun := make
  map_add' := make21_add
  map_smul' := make21_smul
end StructureCompetition.Physical45

namespace StructureCompetition.Physical45.Center
open Polynomial IsolatedGaps Set Filter Topology Metric MeasureTheory
variable (y : Center)
def t := quartic y.a y.b y.c
def free : ℝ[X] := C y.e₀ + C y.e₁*X + C y.e₂*X^2 + C y.e₄*X^4
def origin : ℝ[X] := y.t^11 + y.free
def raw (P : Ambient) (r : ℝ) := y.origin + r • make P
def normalize (P : Ambient) (r : ℝ) :=
  (lead P r)⁻¹ • taylor (r*shift P r) (y.raw P r)
def lift (i : Fin 10) : ℝ[X] := y.t^i.val * X^3
def proj (i : Fin 10) : ℝ[X] →ₗ[ℝ] ℝ := entry y.a y.b y.c (4*i.val+3)
@[local instance 2014] theorem variation._proof_2 : Nat.AtLeastTwo (43 + 1) := Nat.instAtLeastTwoHAddOfNat 43
@[local instance 2014] theorem variation._proof_1 : @NeZero ℕ (@Zero.ofOfNat0 ℕ (instOfNatNat (nat_lit 0))) (44 + 1) := Nat.instNeZeroSucc
def variation (P : Ambient) : ℝ[X] :=
  make P - P 44 • y.origin - (P 43 / 44) • derivative y.origin
def direction (P : Ambient) : Cubic := fun i => y.proj i (y.variation P)
def branch (i : Fin 10) : Ambient := coordinates 45 (y.lift i)
def put (w : Cubic) : Ambient := ∑ i : Fin 10, w i • y.branch i
@[local instance 2015] theorem change._proof_1 : @NeZero ℕ (@Zero.ofOfNat0 ℕ (instOfNatNat (nat_lit 0))) (44 + 1) := Nat.instNeZeroSucc
def change (P : Ambient) (r : ℝ) :=
  (lead P r)⁻¹ • (taylor (r*shift P r) (make P) +
    shift P r • inc y.origin (r*shift P r) - P 44 • y.origin)
section
@[local instance 2016] theorem scale._proof_2 : Nat.AtLeastTwo (3 + 1) := Nat.instAtLeastTwoHAddOfNat 3
@[local instance 2016] theorem scale._proof_1 : @NeZero ℕ (@Zero.ofOfNat0 ℕ (instOfNatNat (nat_lit 0))) (9 + 1) := Nat.instNeZeroSucc
def scale (P : Ambient) (r : ℝ) := root3 (r*y.direction P 9/4)
def weight (P : Ambient) (r : ℝ) (j : ℕ) :=
  (4 * entry y.a y.b y.c j (y.change P r) / y.direction P 9) *
    y.scale P r ^ (3 - j%4)
@[local instance 2017] theorem limiting._proof_1 : Nat.AtLeastTwo (3 + 1) := Nat.instAtLeastTwoHAddOfNat 3
@[local instance 2017] theorem limiting._proof_2 : @NeZero ℕ (@Zero.ofOfNat0 ℕ (instOfNatNat (nat_lit 0))) (9 + 1) := Nat.instNeZeroSucc
def limiting (P : Ambient) : Cubic := fun i => 4*y.direction P i / y.direction P 9
def rows (P : Ambient) (r : ℝ) : Ambient := fun j => y.weight P r j.val
def factors (z : Data) := (y.rows z.1 z.2, lead z.1 z.2, (lead z.1 z.2)⁻¹,
    z.2*shift z.1 z.2,y.scale z.1 z.2)
end
structure Good (P : Ambient) (r B : ℝ) : Prop where
  regular : y.direction P 9 ≠ 0
  leading : lead P r ≠ 0
  cap : ‖y.factors (P,r)‖ < B
def ordinaryPair (P : Ambient) (r : ℝ) :=
  (y.scale P r,active y.a y.b y.c (y.scale P r) (y.normalize P r))
def center45 : Coefficients := read45.symm (readLin y.origin)
def proj4 : ℝ[X] →ₗ[ℝ] Shape :=
  LinearMap.pi (fun i : Fin 4 => entry y.a y.b y.c (16-4*i.val))
@[local instance 2500] theorem observe._proof_11 : RingHomCompTriple (RingHom.id ℝ) (RingHom.id ℝ) (RingHom.id ℝ) := RingHomCompTriple.ids
def observe : Factor →L[ℝ] Shape :=
  (y.proj4.comp (build21.comp read21.toLinearEquiv.toLinearMap)).toContinuousLinearMap
end StructureCompetition.Physical45.Center

namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology StructureCompetition.PencilSelection
open scoped ContDiff
abbrev Eleven := Fin 11 → ℝ
abbrev Thirteen := Fin 13 → ℝ
abbrev Chart := Eleven × Thirteen × Thirteen × ℝ × ℝ
@[local instance 2018] theorem T._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
@[local instance 2018] theorem discriminant._proof_1 : Nat.AtLeastTwo (3 + 1) := Nat.instAtLeastTwoHAddOfNat 3
@[local instance 2018] theorem armGuard._proof_1 : @NeZero ℕ (@Zero.ofOfNat0 ℕ (instOfNatNat (nat_lit 0))) (12 + 1) := Nat.instNeZeroSucc
@[local instance 2018] theorem H._proof_1 : @NeZero ℕ (@Zero.ofOfNat0 ℕ (instOfNatNat (nat_lit 0))) (10 + 1) := Nat.instNeZeroSucc
def H (t U : ℝ[X]) (w : Eleven) :=
  t^2 + C (w 0)*U*t + C (w 3)*U^2*t + C (w 6)*U^3
def T (t U : ℝ[X]) (w : Eleven) :=
  t^3 + U*(C (w 1)*t^2 + C (w 2)*t) + U^2*(C (w 4)*t^2 + C (w 5)*t) +
    U^3*(C (w 6 + w 3*w 1 + w 0*w 4 - 2*w 0*w 3)*t + C (w 7))
def shiftU (w : Eleven) := w 1 - w 0
def shiftSq (w : Eleven) := w 4 - w 3
def pivot (w : Eleven) :=
  w 6-w 3*shiftU w-w 0*shiftSq w+2*shiftU w*shiftSq w
def interpolate (z : Chart) (v : ℝ) : Thirteen := z.2.1 + v • z.2.2.1
def discriminant (z : Chart) : ℝ := z.2.2.2.1^2 - 4*z.2.2.2.2
def root (z : Chart) (v : ℝ) := v^2-z.2.2.2.1*v+z.2.2.2.2 = 0
def armGuard (z : Chart) (v : ℝ) := 0 < 1-4*v*(interpolate z v 0)
structure Strict (z : Chart) : Prop where
  distinct : 0 < discriminant z
  split : ∀ v, root z v → armGuard z v
  fourth : pivot z.1 ≠ 0
@[local instance 2019] theorem shortM._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
@[local instance 2019] theorem shortN._proof_1 : @NeZero ℕ (@Zero.ofOfNat0 ℕ (instOfNatNat (nat_lit 0))) (12 + 1) := Nat.instNeZeroSucc
def shortN (t U : ℝ[X]) (d : Thirteen) :=
  C (d 1)*t+C (d 3)*U+C (d 5)*U^2
def shortM (t U : ℝ[X]) (d : Thirteen) :=
  C (1/2:ℝ)*(C (d 2)*t+C (d 4)*U+C (d 6)*U^2)
def N (t U : ℝ[X]) (w : Eleven) (d : Thirteen) :=
  H t U w + shortN t U d
def M (t U : ℝ[X]) (w : Eleven) (d : Thirteen) :=
  T t U w + shortM t U d
def readout (t U : ℝ[X]) (w : Eleven) (d : Thirteen) :=
  C (d 7)*T t U w+C (d 8)*H t U w+C (d 9)*t+C (d 10)+C (d 11)*U+C (d 12)*U^2
@[local instance 2020] theorem P₁._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
@[local instance 2020] theorem P₀._proof_1 : @NeZero ℕ (@Zero.ofOfNat0 ℕ (instOfNatNat (nat_lit 0))) (12 + 1) := Nat.instNeZeroSucc
def P₀ (t U : ℝ[X]) (z : Chart) :=
  let n := N t U z.1 z.2.1
  let m := M t U z.1 z.2.1
  C (z.2.1 0)*n^2+n*m+readout t U z.1 z.2.1
def P₁ (t U : ℝ[X]) (z : Chart) :=
  let n := N t U z.1 z.2.1
  let m := M t U z.1 z.2.1
  let u := shortN t U z.2.2.1
  let w := shortM t U z.2.2.1
  C (z.2.2.1 0)*n^2+2*C (z.2.1 0)*n*u+n*w+u*m+m^2+readout t U z.1 z.2.2.1
def P₂ (t U : ℝ[X]) (z : Chart) :=
  let n := N t U z.1 z.2.1
  let m := M t U z.1 z.2.1
  let u := shortN t U z.2.2.1
  let w := shortM t U z.2.2.1
  2*C (z.2.2.1 0)*n*u+C (z.2.1 0)*u^2+u*w+2*m*w
def P₃ (t U : ℝ[X]) (z : Chart) :=
  C (z.2.2.1 0)*(shortN t U z.2.2.1)^2+(shortM t U z.2.2.1)^2
@[local instance 2021] theorem F._proof_1 : @NeZero ℕ (@Zero.ofOfNat0 ℕ (instOfNatNat (nat_lit 0))) (10 + 1) := Nat.instNeZeroSucc
def G (t U : ℝ[X]) (z : Chart) :=
  P₀ t U z-C z.2.2.2.2*P₂ t U z-C (z.2.2.2.1*z.2.2.2.2)*P₃ t U z
def F (t U : ℝ[X]) (z : Chart) :=
  P₁ t U z+C z.2.2.2.1*P₂ t U z+C (z.2.2.2.1^2-z.2.2.2.2)*P₃ t U z-
    C (z.1 8)*G t U z
abbrev TableEntries := ℝ × ℝ × ℝ × ℝ
abbrev Keys := Fin 4 ⊕ Fin 11 ⊕ Fin 13 ⊕ Fin 13 ⊕ Bool
abbrev Symbol := MvPolynomial Keys ℝ
def physicalTable (a b c τ : ℝ) : TableEntries :=
  (-a*τ^2,-b*τ^3,-c*τ^4,τ^4)
def assign (s : TableEntries) (z : Chart) : Keys → ℝ
  | .inl i => ![s.1,s.2.1,s.2.2.1,s.2.2.2] i
  | .inr (.inl i) => z.1 i
  | .inr (.inr (.inl i)) => z.2.1 i
  | .inr (.inr (.inr (.inl i))) => z.2.2.1 i
  | .inr (.inr (.inr (.inr false))) => z.2.2.2.1
  | .inr (.inr (.inr (.inr true))) => z.2.2.2.2
def specialize (s : TableEntries) (z : Chart) : Symbol →+* ℝ :=
  MvPolynomial.eval (assign s z)
def tabVar (i : Fin 4) : Symbol := MvPolynomial.X (.inl i)
def sharedVar (i : Fin 11) : Symbol := MvPolynomial.X (.inr (.inl i))
def offsetVar (i : Fin 13) : Symbol := MvPolynomial.X (.inr (.inr (.inl i)))
def slopeVar (i : Fin 13) : Symbol := MvPolynomial.X (.inr (.inr (.inr (.inl i))))
def lastVar (i : Bool) : Symbol := MvPolynomial.X (.inr (.inr (.inr (.inr i))))
/-- Polynomial expressions in the quartic and linear slots. -/
inductive Formula where
  | scalar (p : Symbol)
  | quart
  | lin
  | sum (p q : Formula)
  | product (p q : Formula)
instance : Add Formula := ⟨Formula.sum⟩
instance : Mul Formula := ⟨Formula.product⟩
instance : Sub Formula := ⟨fun p q => p + Formula.scalar (-1) * q⟩
def twice (p : Formula) := p*p
def thrice (p : Formula) := p*p*p
structure Term where
  i : ℕ
  j : ℕ
  scalar : Symbol
def Term.times (a b : Term) : Term :=
  ⟨a.i+b.i,a.j+b.j,a.scalar*b.scalar⟩
def Formula.limit : Formula → ℕ
  | scalar _ => 0
  | quart => 4
  | lin => 1
  | sum p q => max p.limit q.limit
  | product p q => p.limit + q.limit
def Formula.terms : Formula → List Term
  | scalar p => [⟨0,0,p⟩]
  | quart => [⟨1,0,1⟩]
  | lin => [⟨0,1,1⟩]
  | sum p q => p.terms ++ q.terms
  | product p q => p.terms.flatMap fun a => q.terms.map a.times
@[local instance 2022] theorem reduce._unary._proof_1 : @NeZero ℕ (@Zero.ofOfNat0 ℕ (instOfNatNat (nat_lit 0))) (3 + 1) := Nat.instNeZeroSucc
def delta (k n : ℕ) : Symbol := if k = n then 1 else 0
def reduce (k : ℕ) (i j : ℕ) : Symbol :=
  match j with
  | 0 => delta k (4*i)
  | 1 => delta k (4*i+1)
  | 2 => delta k (4*i+2)
  | 3 => delta k (4*i+3)
  | m+4 => tabVar 0 * reduce k i (m+2) + tabVar 1 * reduce k i (m+1) +
      tabVar 2 * reduce k i m + tabVar 3 * reduce k (i+1) m
termination_by j
def Term.row (k : ℕ) (v : Term) := v.scalar*reduce k v.i v.j
def Formula.coefficient (f : Formula) (k : ℕ) : Symbol :=
  (f.terms.map (Term.row k)).sum
def Formula.slot (f : Formula) (k : ℕ) (s : TableEntries) (z : Chart) :=
  specialize s z (f.coefficient k)
@[local instance 2023] theorem tForm._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
@[local instance 2023] theorem nTailForm._proof_1 : @NeZero ℕ (@Zero.ofOfNat0 ℕ (instOfNatNat (nat_lit 0))) (12 + 1) := Nat.instNeZeroSucc
@[local instance 2023] theorem hForm._proof_1 : @NeZero ℕ (@Zero.ofOfNat0 ℕ (instOfNatNat (nat_lit 0))) (10 + 1) := Nat.instNeZeroSucc
open Formula
def hForm : Formula :=
  twice quart + scalar (sharedVar 0)*lin*quart +
    scalar (sharedVar 3)*twice lin*quart + scalar (sharedVar 6)*thrice lin
def tForm : Formula :=
  thrice quart + lin*(scalar (sharedVar 1)*twice quart + scalar (sharedVar 2)*quart) +
    twice lin*(scalar (sharedVar 4)*twice quart + scalar (sharedVar 5)*quart) +
    thrice lin*(scalar (sharedVar 6+sharedVar 3*sharedVar 1+sharedVar 0*sharedVar 4-
      2*sharedVar 0*sharedVar 3)*quart + scalar (sharedVar 7))
def nTailForm (d : Fin 13 → Symbol) : Formula :=
  scalar (d 1)*quart+scalar (d 3)*lin+scalar (d 5)*twice lin
def mTailForm (d : Fin 13 → Symbol) : Formula :=
  scalar (MvPolynomial.C (1/2:ℝ))*(scalar (d 2)*quart+scalar (d 4)*lin+scalar (d 6)*twice lin)
def readForm (d : Fin 13 → Symbol) : Formula :=
  scalar (d 7)*tForm+scalar (d 8)*hForm+scalar (d 9)*quart+scalar (d 10)+
    scalar (d 11)*lin+scalar (d 12)*twice lin
def nForm := hForm+nTailForm offsetVar
def mForm := tForm+mTailForm offsetVar
@[local instance 2024] theorem oneForm._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
@[local instance 2024] theorem zeroForm._proof_1 : @NeZero ℕ (@Zero.ofOfNat0 ℕ (instOfNatNat (nat_lit 0))) (12 + 1) := Nat.instNeZeroSucc
@[local instance 2024] theorem upperForm._proof_1 : @NeZero ℕ (@Zero.ofOfNat0 ℕ (instOfNatNat (nat_lit 0))) (10 + 1) := Nat.instNeZeroSucc
def zeroForm :=
  scalar (offsetVar 0)*twice nForm+nForm*mForm+readForm offsetVar
def oneForm :=
  let u := nTailForm slopeVar
  let w := mTailForm slopeVar
  scalar (slopeVar 0)*twice nForm+scalar 2*scalar (offsetVar 0)*nForm*u+nForm*w+
    u*mForm+twice mForm+readForm slopeVar
def twoForm :=
  let u := nTailForm slopeVar
  let w := mTailForm slopeVar
  scalar 2*scalar (slopeVar 0)*nForm*u+scalar (offsetVar 0)*twice u+u*w+scalar 2*mForm*w
def threeForm :=
  scalar (slopeVar 0)*twice (nTailForm slopeVar)+twice (mTailForm slopeVar)
def lowerForm :=
  zeroForm-scalar (lastVar true)*twoForm-scalar (lastVar false*lastVar true)*threeForm
def upperForm :=
  oneForm+scalar (lastVar false)*twoForm+scalar (lastVar false^2-lastVar true)*threeForm-
    scalar (sharedVar 8)*lowerForm
def outputForm :=
  upperForm*lowerForm+(scalar (sharedVar 9)*tForm+scalar (sharedVar 10)*hForm)
def model (s : TableEntries) (z : Chart) : Fin 39 → ℝ :=
  fun i => outputForm.slot (Physical45.slot i) s z
def shapeSlot (i : Fin 4) : ℕ := 16 - 4*i.val
def shape (s : TableEntries) (z : Chart) : Fin 4 → ℝ :=
  fun i => lowerForm.slot (shapeSlot i) s z
@[local instance 2025] theorem offset4._proof_2 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
@[local instance 2025] theorem offset4._proof_1 : @NeZero ℕ (@Zero.ofOfNat0 ℕ (instOfNatNat (nat_lit 0))) (12 + 1) := Nat.instNeZeroSucc
/-- First correction for the four shape coordinates. -/
def offset4 (z : Chart) :=
  z.2.1 1-z.2.2.2.2*(2*((1/2)*z.2.2.1 2))
def offset3 (z : Chart) (x : ℝ) :=
  2*x*z.2.1 1+(1/2)*z.2.1 2-z.2.2.2.2*(2*z.2.2.1 0*z.2.2.1 1)
def offset2 (z : Chart) (x : ℝ) :=
  let y := z.2.1 1
  let d := (1/2)*z.2.1 2
  let r := z.2.2.1 0
  let s := z.2.2.1 1
  let e := (1/2)*z.2.2.1 2
  x*y^2+y*d-z.2.2.2.2*(2*r*y*s+x*s^2+s*e+2*d*e)-
    z.2.2.2.1*z.2.2.2.2*(r*s^2+e^2)
@[local instance 2026] theorem nilValues._proof_1 : @NeZero ℕ (@Zero.ofOfNat0 ℕ (instOfNatNat (nat_lit 0))) (12 + 1) := Nat.instNeZeroSucc
@[local instance 2026] theorem setFour._proof_1 : @NeZero ℕ (@Zero.ofOfNat0 ℕ (instOfNatNat (nat_lit 0))) (3 + 1) := Nat.instNeZeroSucc
def setFour (d : Thirteen) (w : Fin 4 → ℝ) : Thirteen :=
  ![w 0,d 1,d 2,d 3,d 4,d 5,d 6,w 1,w 2,w 3,d 10,d 11,d 12]
def replaceFour (z : Chart) (w : Fin 4 → ℝ) : Chart :=
  (z.1,setFour z.2.1 w,z.2.2)
def removeOffsets (z : Chart) : Fin 4 → ℝ :=
  let x := z.2.1 0-offset4 z
  ![x,z.2.1 7-offset3 z x,z.2.1 8-offset2 z x,z.2.1 9]
def leaveNil (z : Chart) := replaceFour z (removeOffsets z)
@[local instance 2027] theorem fromGap._proof_1 : Nat.AtLeastTwo (3 + 1) := Nat.instAtLeastTwoHAddOfNat 3
def withLast (z : Chart) (x : ℝ) : Chart :=
  (z.1,z.2.1,z.2.2.1,z.2.2.2.1,x)
def fromGap (d : Chart) :=
  withLast d ((d.2.2.2.1^2-d.2.2.2.2^2)/4)
def decodeBox (d : Chart) := leaveNil (fromGap d)
end StructureCompetition.Marks45

namespace StructureCompetition.Transition45
open Filter Topology Set
section
variable {P X Y S : Type*}
def fiber (K : Set X) (f : P × X → Y) (y : Y) (p : P) : Set X :=
  {x | x ∈ K ∧ f (p,x) = y}
def shapes (K : Set X) (f : P × X → Y) (y : Y) (v : P × X → S) (p : P) : Set S :=
  (fun x => v (p,x)) '' fiber K f y p
end
section
variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
def Regular (f : P × X → Y) (z : P × X) :=
  (fderiv ℝ f z ∘L .inr ℝ P X).IsInvertible
end
abbrev Shape := Fin 4 → ℝ
abbrev Rest := Fin 34 → ℝ
abbrev Normal := Shape × ℝ × Rest
abbrev Slots := Fin 39 → ℝ
def centralShape : Shape := fun i =>
  if i.val = 0 then -1 else if i.val = 1 then 1 else if i.val = 2 then 0 else -1
def cube (r : ℝ) := Metric.closedBall centralShape r
def box (r η L : ℝ) : Set Normal :=
  cube r ×ˢ Icc η L ×ˢ Metric.closedBall (0 : Rest) L
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
attribute [local instance 2500] NormedField.toNormedSpace
structure Exact (K : Set Normal) (f : P × Normal → Slots) (v : P × Normal → Shape)
    (G : Set (P × Normal)) (m : ℕ) (δ : ℝ) (p : P) (y : Slots) : Prop where
  finite : (fiber K f y p).Finite
  finite_shapes : (shapes K f y v p).Finite
  count : (fiber K f y p).ncard = m
  shape_count : (shapes K f y v p).ncard = m
  valid : ∀ a ∈ fiber K f y p, a ∈ interior K ∧ (p,a) ∈ G ∧ Regular f (p,a)
  separated : ∀ a ∈ fiber K f y p, ∀ b ∈ fiber K f y p,
    a ≠ b → δ < dist (v (p,a)) (v (p,b))
end StructureCompetition.Transition45

namespace StructureCompetition.Physical45
open Polynomial Marks45 Transition45 PencilSelection Set
def guards (χ : Normal → Chart) : Set (ℝ × Normal) := {x | Strict (χ x.2)}
def arrange (x : Normal) : Chart :=
  (fun i => x.2.2 ⟨i.val,Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 11 23)⟩,
    ![x.1 0,x.2.2 11,x.2.2 12,x.2.2 13,x.2.2 14,x.2.2 15,x.2.2 16,
      x.1 1,x.1 2,x.1 3,x.2.2 17,x.2.2 18,x.2.2 19],
    fun i => x.2.2 ⟨20+i.val,Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt 20) (Nat.le_add_right 33 1)⟩,x.2.2 33,x.2.1)
def chart (x : Normal) := decodeBox (arrange x)
structure LastProduct (p F G : ℝ[X]) : Prop where
  upper : F.natDegree = 24
  lower : G.natDegree = 20
  gate : ∃ R : Reg, Program initial 6 R ∧ F ∈ R ∧ G ∈ R ∧
    ∃ u : ℝ, u ≠ 0 ∧ p-u • (F*G) ∈ R
end StructureCompetition.Physical45

namespace StructureCompetition.Physical45.Center
open Polynomial Marks45 Transition45 Set IsolatedGaps
variable (y : Center) (χ : Normal → Chart)
def tableAt (τ : ℝ) := physicalTable y.a y.b y.c τ
def isRoot (P : Ambient) (r : ℝ) (z : Chart) :=
  model (y.tableAt (y.scale P r)) z = (y.ordinaryPair P r).2
def lower (τ : ℝ) (z : Chart) := G y.t (C τ*X) z
def physicalMap (z : ℝ × Normal) : Active := model (y.tableAt z.1) (χ z.2)
def physicalShape (z : ℝ × Normal) : Transition45.Shape := shape (y.tableAt z.1) (χ z.2)
def actualRoots (K : Set Normal) (P : Ambient) (r : ℝ) :=
  {x ∈ K | y.isRoot P r (χ x)}
def actualFactor (P : Ambient) (r : ℝ) (x : Normal) :=
  factor (y.lower (y.scale P r) (χ x))
def counted (K : Set Normal) (m : ℕ) (δ : ℝ) (d : ℝ × Active) :=
  Exact K (y.physicalMap χ) (y.physicalShape χ) (guards χ) m δ d.1 d.2
structure Realized (K : Set Normal) (m : ℕ) (δ : ℝ) (P : Ambient) (r : ℝ) : Prop where
  atlas : y.counted χ K m δ (y.ordinaryPair P r)
  finite : (y.actualRoots χ K P r).Finite
  count : (y.actualRoots χ K P r).ncard = m
  inside : ∀ x ∈ y.actualRoots χ K P r, x ∈ interior K ∧ Strict (χ x)
  programs : ∀ x ∈ y.actualRoots χ K P r, (y.raw P r).natDegree = 44 ∧
    ∃ R, PencilSelection.Program PencilSelection.initial 7 R ∧ y.raw P r ∈ R
  exact_factor : ∀ x ∈ y.actualRoots χ K P r, (y.lower (y.scale P r) (χ x)).natDegree = 20
  apart : ∀ x ∈ y.actualRoots χ K P r, ∀ z ∈ y.actualRoots χ K P r, x ≠ z →
    δ / (‖y.observe‖ + 1) < dist (y.actualFactor χ P r x) (y.actualFactor χ P r z)
def undoTime (P : Physical45.Ambient) (r : ℝ) := -(r*shift P r)
def lowerActual (P : Physical45.Ambient) (r : ℝ) (z : Marks45.Chart) :=
  taylor (undoTime P r) (y.lower (y.scale P r) z)
structure BoxCounts (K L : Set Normal) (m n : ℕ) (δ ε B : ℝ) (P : Ambient) (r : ℝ) : Prop where
  bounded : y.Good P r B
  first : y.Realized χ K m δ P r
  second : y.Realized χ L n ε P r
  outer : 3 ≤ n
  genuine : (y.raw P r).natDegree = 44 ∧
    ∃ R, PencilSelection.Program PencilSelection.initial 7 R ∧ y.raw P r ∈ R
end StructureCompetition.Physical45.Center

namespace StructureCompetition.Physical45.Weights
open Polynomial Marks45 Transition45 Set Filter Topology
abbrev Bank (n : ℕ) := Fin n → ℝ[X]
def line {n : ℕ} (S : Bank n) (w : Fin n → ℝ) : ℝ[X] :=
  ∑ i, C (w i) * S i
def Read (B : ℝ) {n : ℕ} (S : Bank n) (p : ℝ[X]) :=
  ∃ w : Fin n → ℝ, ‖w‖ ≤ B ∧ line S w = p
inductive Built (B : ℝ) : (n : ℕ) → Bank n → Prop
  | start : Built B 2 ![1,X]
  | append {n : ℕ} {S : Bank n} {p q : ℝ[X]} :
      Built B n S → Read B S p → Read B S q → Built B (n+1) (Fin.cons (p*q) S)
def Seven (B : ℝ) (p f g : ℝ[X]) :=
  ∃ S : Bank 8, Built B 8 S ∧ Read B S f ∧ Read B S g ∧
    Read B (Fin.cons (f*g) S) p
def upperActual (y : Center) (P : Ambient) (r : ℝ) (z : Marks45.Chart) :=
  taylor (Center.undoTime P r) (F y.t (C (y.scale P r)*X) z)
def Uses (y : Center) (P : Ambient) (r : ℝ) (z : Marks45.Chart) (A : ℝ) :=
  Seven A (y.raw P r) (upperActual y P r z) (y.lowerActual P r z)
def RealWeights (y : Center) (K : Set Normal) (A : ℝ) (P : Ambient) (r : ℝ) :=
  ∀ x ∈ y.actualRoots chart K P r, Uses y P r (chart x) A ∧
    LastProduct (y.raw P r) (upperActual y P r (chart x)) (y.lowerActual P r (chart x))
def UniformInputs (p : ℝ[X]) (m : ℕ) (d A : ℝ) :=
  ∃ S : Set ℝ[X], S.Finite ∧ S.ncard = m ∧
    (∀ g ∈ S, ∃ f, LastProduct p f g ∧ Seven A p f g) ∧
    ∀ g ∈ S, ∀ h ∈ S, g ≠ h → d < dist (factor g) (factor h)
structure BoundedCounts (y : Center) (K L : Set Normal) (m n : ℕ)
    (δ ε B A d e : ℝ) (P : Ambient) (r : ℝ) : Prop where
  counts : y.BoxCounts chart K L m n δ ε B P r
  inner : RealWeights y K A P r
  outer : RealWeights y L A P r
  first : UniformInputs (y.raw P r) m d A
  second : UniformInputs (y.raw P r) n e A
end StructureCompetition.Physical45.Weights

namespace StructureCompetition.Physical45.Radial
def fiveTarget : Cubic := ![
  23392207123519680495850434267208443/17089883018904783156983047173219200,
  22420398002412767039775726045494247/8544941509452391578491523586609600,
  3345753535563215498255331679352537/2136235377363097894622880896652400,
  1205767673720038377114209058560083/267029422170387236827860112081550,
  -21890939790153255306603336995977321/17089883018904783156983047173219200,
  -3536345207569835748459265996033041/8544941509452391578491523586609600,
  3295370165301025248327000084580353/17089883018904783156983047173219200,
  1944404101764326586192530136058809/4272470754726195789245761793304800,
  314320082976921979518964359122679/267029422170387236827860112081550,
  4]
namespace FiveReduction
def ray : Cubic := Pi.single 4 1
open Marks45 Transition45 Set Metric MeasureTheory IsolatedGaps Weights
/-- One radius for the eleven inner counts, with ten outer roots and uniform bounds. -/
theorem printed_boxes (y : Center) :
    ∃ (a b η L A r₀ : ℝ) (t : Fin 11 → ℝ) (Ω : Fin 11 → Set Ambient),
      0 < a ∧ a < b ∧ 0 < η ∧ η < L ∧ 0 < A ∧ 0 < r₀ ∧
      IsCompact (box a η L) ∧ IsCompact (box b η L) ∧
      Transition45.cube a ⊆ interior (Transition45.cube b) ∧ box a η L ⊆ box b η L ∧
      (∀ i : Fin 11,
        let w := fiveTarget + t i • ray
        0 < t i ∧ w 9 = 4 ∧ y.direction (y.put w) = w ∧ y.limiting (y.put w) = w ∧
        IsOpen (Ω i) ∧ (Ω i).Nonempty ∧ y.put w ∈ Ω i ∧
        ∃ δ ε B d e : ℝ, 0 < δ ∧ 0 < ε ∧ 0 < B ∧ 0 < d ∧ 0 < e ∧
          ∀ P ∈ Ω i, ∀ r : ℝ, 0 < |r| → |r| < r₀ →
            BoundedCounts y (box a η L) (box b η L) i.val 10 δ ε B A d e P r) ∧
      ∃ κ ρ e : ℝ, 0 < κ ∧ 0 < ρ ∧ 0 < e ∧ ∀ r : ℝ, 0 < r → r < ρ →
        ∃ U : Set Coefficients, IsOpen U ∧ U.Nonempty ∧ U ⊆ ball y.center45 r ∧
          volume U = ENNReal.ofReal κ * volume (ball y.center45 r) ∧
          ∀ z ∈ U, UniformInputs (make (read45 z)) 10 e A := by sorry
end FiveReduction
end StructureCompetition.Physical45.Radial
end
