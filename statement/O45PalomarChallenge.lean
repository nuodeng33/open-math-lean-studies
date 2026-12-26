module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Tactic
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
/-! Exact O45 theorem endpoints. Only statement-side placeholders; no proof module imports. -/
namespace MAIS.AlignmentFrontier
end MAIS.AlignmentFrontier
namespace MAIS.HermiteQuery
end MAIS.HermiteQuery
namespace MAIS.O45
end MAIS.O45
namespace MAIS.O45AreaKernel
end MAIS.O45AreaKernel
namespace MAIS.O45ClipBranch
end MAIS.O45ClipBranch
namespace MAIS.O45ClippedArea
end MAIS.O45ClippedArea
namespace MAIS.O45CyclicCover
end MAIS.O45CyclicCover
namespace MAIS.O45GainGraph
end MAIS.O45GainGraph
namespace MAIS.O45Integrals
end MAIS.O45Integrals
namespace MAIS.O45Kernel
end MAIS.O45Kernel
namespace MAIS.O45OptimalDictionaries
end MAIS.O45OptimalDictionaries
namespace MAIS.O45RecoveryDecision
end MAIS.O45RecoveryDecision
namespace MAIS.O45StripArithmetic
end MAIS.O45StripArithmetic
namespace MAIS.O45SymbolicCuts
end MAIS.O45SymbolicCuts
namespace MAIS.O45Transfer
end MAIS.O45Transfer
namespace MAIS.O51Global
end MAIS.O51Global
namespace MAIS.O51LocalBoundary
end MAIS.O51LocalBoundary
namespace MAIS.ParametricElimination
end MAIS.ParametricElimination
namespace MAIS.ParametricPolynomials
end MAIS.ParametricPolynomials
namespace MAIS.ParametricSignature
end MAIS.ParametricSignature
namespace MAIS.PhaseSymmetry
end MAIS.PhaseSymmetry
namespace MAIS.Planar
end MAIS.Planar
namespace MAIS.PolynomialBranches
end MAIS.PolynomialBranches
namespace MAIS.PolynomialSigns
end MAIS.PolynomialSigns
namespace MAIS.RealQuantifierElimination
end MAIS.RealQuantifierElimination
namespace MAIS.RealSignature
end MAIS.RealSignature
namespace MAIS.SymmetricElimination
end MAIS.SymmetricElimination
/- Original source module O45CosineBridge -/
section
namespace Palomar.O45
noncomputable section
abbrev Plane := ℝ × ℝ
def dot (u v : Plane) := u.1*v.1+u.2*v.2
def axes : Fin 4 → Plane := ![(1,0),(-1,0),(0,1),(0,-1)]
def Cos {ι : Type} (ε : ℝ) (D : ι → Plane) : Prop :=
 ∃ f : Fin 4 → ι, Function.Injective f ∧ ∀ i, D (f i) ≠ 0 ∧
   1-ε ≤ dot (axes i) (D (f i)) / Real.sqrt (dot (D (f i)) (D (f i)))
abbrev Wcol (w₁ w₂:ℝ) (i:Fin 2) := if i=0 then w₁ else w₂
def ScalarCos {ι : Type} (ε w₁ w₂:ℝ) (D:ι→ℝ) : Prop :=
 ∃ f : {i:Fin 2 // Wcol w₁ w₂ i ≠ 0} → ι, Function.Injective f ∧
 ∀ i, D (f i) ≠ 0 ∧ 1-ε ≤ ((Wcol w₁ w₂ i)/|Wcol w₁ w₂ i|)*(D (f i)/|D (f i)|)
end
end Palomar.O45
end
/- Original source module MAISPlanarCoding -/
section
open Set
open scoped Interval
namespace MAIS.Planar
noncomputable section
/-- The positive-half density of one sparse coordinate difference, evaluated
at a nonnegative displacement. -/
def halfDensity (s x : ℝ) : ℝ :=
  (1 - s) * (1 - (1 - s) * x)
/-- Integrating one coordinate against the atom and the two half-densities of
a sparse coordinate difference. The parameter `s` is the inactive mass of
one original coordinate. -/
def differenceExpectation (s : ℝ) (f : ℝ → ℝ) : ℝ :=
  s ^ 2 * f 0 +
  (∫ x in 0..1, halfDensity s x * f x) +
  (∫ x in 0..1, halfDensity s x * f (-x))
end
end MAIS.Planar
end
/- Original source module MAISO45 -/
section
open scoped BigOperators
open Finset
namespace MAIS.O45
noncomputable section
abbrev Plane := ℝ × ℝ
def dot (u v : Plane) : ℝ := u.1 * v.1 + u.2 * v.2
def reconstruction {ι : Type*} [Fintype ι] (D : ι → Plane) (z : ι → ℝ) : Plane :=
  (∑ i, z i * (D i).1, ∑ i, z i * (D i).2)
def codeGain {ι : Type*} [Fintype ι] (τ : ℝ) (D : ι → Plane)
    (h : Plane) (z : ι → ℝ) : ℝ :=
  let p := reconstruction D z
  2 * dot h p - dot p p - 2 * τ * ∑ i, z i
/-- The largest gain is the supremum over finite nonnegative codes. The
adjacent-sector and large-penalty theorems supply maximizing witnesses. -/
def dictionaryGain {ι : Type*} [Fintype ι] (τ : ℝ) (D : ι → Plane)
    (h : Plane) : ℝ :=
  sSup {g | ∃ z : ι → ℝ, (∀ i, 0 ≤ z i) ∧ codeGain τ D h z = g}
/-- Expected gain under the four-feature antipodal source, using the
difference distribution already formalized in MAIS.Planar. -/
def populationGain {ι : Type*} [Fintype ι] (s τ : ℝ) (D : ι → Plane) : ℝ :=
  MAIS.Planar.differenceExpectation s fun x =>
    MAIS.Planar.differenceExpectation s fun y => dictionaryGain τ D (x, y)
def admissible {ι : Type*} (D : ι → Plane) : Prop := ∀ i, dot (D i) (D i) ≤ 1
/-- The gain of a scalar interpreter with nonnegative coefficients. -/
def scalarCodeGain {ι : Type*} [Fintype ι] (τ : ℝ) (D : ι → ℝ) (h : ℝ)
    (z : ι → ℝ) : ℝ :=
  let p := ∑ i, z i * D i
  2 * h * p - p ^ 2 - 2 * τ * ∑ i, z i
end
end MAIS.O45
end
/- Original source module MAISO45ClippedArea -/
section
open Filter MeasureTheory Set
open scoped Interval
namespace MAIS.O45ClippedArea
noncomputable section
/-- Enumerate possible abscissae using just arithmetic. The list can
contain extra cuts, and includes zero from total division by zero. The
vertical-slice proof permits any interior refinement of the true cuts. -/
def candidateAbscissae {R : Type*} [Zero R] [One R] [Neg R] [Sub R] [Div R]
    (coefficients : List (R × R × R)) : List R :=
  let lines : List (R × R) := (0,0) :: (0,1) ::
    coefficients.map (fun g => (-g.1 / g.2.1, -g.2.2 / g.2.1))
  coefficients.map (fun g => -g.2.2 / g.1) ++
    lines.flatMap (fun F => lines.map (fun G => -(G.2 - F.2) / (G.1 - F.1)))
end
end MAIS.O45ClippedArea
end
/- Original source module MAISPolynomialBranches -/
section
open SignType
namespace MAIS.PolynomialBranches
noncomputable section
/-- A finite computation whose branches inspect only polynomial signs. -/
inductive SignTree (ι : Type*) (α : Type*)
  | leaf (value : α)
  | test (polynomial : MvPolynomial ι ℚ) (next : SignType → SignTree ι α)
namespace SignTree
def bind {ι α β : Type*} : SignTree ι α → (α → SignTree ι β) → SignTree ι β
  | .leaf a, f => f a
  | .test p next, f => .test p fun s => (next s).bind f
def run {ι α : Type*} (x : ι → ℝ) : SignTree ι α → α
  | .leaf a => a
  | .test p next => run x (next (sign (MvPolynomial.aeval x p)))
/-- Sequence a finite family of sign tests without fixing the parameters. -/
def sequenceFin {ι α : Type*} : {n : ℕ} → (Fin n → SignTree ι α) → SignTree ι (Fin n → α)
  | 0, _ => .leaf Fin.elim0
  | _ + 1, f => (f 0).bind fun a =>
    (sequenceFin fun i => f i.succ).bind fun tail => .leaf (Fin.cons a tail)
def sequenceFinite {ι α β : Type*} [Fintype α] (f : α → SignTree ι β) : SignTree ι (α → β) :=
  let e := Fintype.equivFin α
  (sequenceFin fun j => f (e.symm j)).bind fun values => .leaf fun i => values (e i)
end SignTree
/-- An arithmetic expression in specialized real parameters. -/
inductive Expr (ι : Type*)
  | polynomial (p : MvPolynomial ι ℚ)
  | add (a b : Expr ι)
  | neg (a : Expr ι)
  | mul (a b : Expr ι)
  | inv (a : Expr ι)
namespace Expr
instance {ι : Type*} : Zero (Expr ι) := ⟨.polynomial 0⟩
instance {ι : Type*} : One (Expr ι) := ⟨.polynomial 1⟩
instance {ι : Type*} : Add (Expr ι) := ⟨.add⟩
instance {ι : Type*} : Neg (Expr ι) := ⟨.neg⟩
instance {ι : Type*} : Mul (Expr ι) := ⟨.mul⟩
instance {ι : Type*} : Inv (Expr ι) := ⟨.inv⟩
instance {ι : Type*} : Sub (Expr ι) := ⟨fun a b => a + -b⟩
instance {ι : Type*} : Div (Expr ι) := ⟨fun a b => a * b⁻¹⟩
structure Fraction (ι : Type*) where
  num : MvPolynomial ι ℚ
  den : MvPolynomial ι ℚ
def fractionTree {ι : Type*} : Expr ι → SignTree ι (Fraction ι)
  | .polynomial p => .leaf ⟨p, 1⟩
  | .add a b => (fractionTree a).bind fun f => (fractionTree b).bind fun g =>
    .leaf ⟨f.num * g.den + g.num * f.den, f.den * g.den⟩
  | .neg a => (fractionTree a).bind fun f => .leaf ⟨-f.num, f.den⟩
  | .mul a b => (fractionTree a).bind fun f => (fractionTree b).bind fun g =>
    .leaf ⟨f.num * g.num, f.den * g.den⟩
  | .inv a => (fractionTree a).bind fun f =>
    .test f.num fun s => if s = 0 then .leaf ⟨0, 1⟩ else .leaf ⟨f.den, f.num⟩
/-- Compile a sign of an arithmetic expression into parameter polynomial tests. -/
def signTree {ι : Type*} (a : Expr ι) : SignTree ι SignType :=
  (fractionTree a).bind fun f => .test (f.num * f.den) .leaf
end Expr
end
end MAIS.PolynomialBranches
end
/- Original source module MAISO45StripArithmetic -/
section
open MAIS.PolynomialBranches MvPolynomial
open scoped Interval
namespace MAIS.O45StripArithmetic
noncomputable section
def rational {ι : Type*} (r : ℚ) : Expr ι := .polynomial (C r)
def power {ι : Type*} (v : Expr ι) : ℕ → Expr ι
  | 0 => 1
  | n + 1 => power v n * v
def sumList {ι : Type*} (terms : List (Expr ι)) : Expr ι :=
  terms.foldr (· + ·) 0
/-- Integrate a monomial over a signed interval. -/
def powerIntegral {ι : Type*} (i : ℕ) (left right : Expr ι) : Expr ι :=
  (power right (i+1) - power left (i+1)) / rational (i+1)
/-- Integrate `x^i (a x + b)^n` by the binomial theorem. -/
def affinePowerIntegral {ι : Type*} (i n : ℕ) (a b left right : Expr ι) : Expr ι :=
  sumList (List.ofFn fun k : Fin (n + 1) =>
    rational (Nat.choose n k) * power a k * power b (n - k) * powerIntegral (i+k) left right)
/-- The contribution of one bivariate monomial between affine lower and
upper bounds. Reversing either pair of bounds gives signed integration. -/
def stripMonomial {ι : Type*} (i j : ℕ) (lower upper : Expr ι × Expr ι)
    (left right : Expr ι) : Expr ι :=
  (affinePowerIntegral i (j+1) upper.1 upper.2 left right -
    affinePowerIntegral i (j+1) lower.1 lower.2 left right) / rational (j+1)
/-- A bivariate monomial with a coefficient specialized by sign branching. -/
structure Term (ι : Type*) where
  xDegree : ℕ
  yDegree : ℕ
  coefficient : Expr ι
namespace Terms
def constant {ι : Type*} (v : Expr ι) : List (Term ι) := [⟨0,0,v⟩]
def first {ι : Type*} : List (Term ι) := [⟨1,0,1⟩]
def second {ι : Type*} : List (Term ι) := [⟨0,1,1⟩]
def neg {ι : Type*} (ts : List (Term ι)) : List (Term ι) :=
  ts.map fun t => {t with coefficient := -t.coefficient}
def times {ι : Type*} (p q : Term ι) : Term ι :=
  ⟨p.xDegree + q.xDegree, p.yDegree + q.yDegree, p.coefficient * q.coefficient⟩
def mul {ι : Type*} (p q : List (Term ι)) : List (Term ι) :=
  p.flatMap fun t => q.map (times t)
def sub {ι : Type*} (p q : List (Term ι)) : List (Term ι) := p ++ neg q
def square {ι : Type*} (p : List (Term ι)) : List (Term ι) := mul p p
end Terms
/-- Integrate a polynomial over a single strip with two affine bounds. -/
def integrateTerms {ι : Type*} (terms : List (Term ι)) (lower upper : Expr ι × Expr ι)
    (left right : Expr ι) : Expr ι :=
  sumList (terms.map fun m => m.coefficient * stripMonomial m.xDegree m.yDegree lower upper left right)
end
end MAIS.O45StripArithmetic
end
/- Original source module MAISO45SymbolicCuts -/
section
open MAIS.PolynomialBranches SignType
namespace MAIS.O45SymbolicCuts
noncomputable section
def insertCut {ι : Type*} (z : Expr ι) : List (Expr ι) → SignTree ι (List (Expr ι))
  | [] => .leaf [z]
  | a :: xs => (z - a).signTree.bind fun s =>
    if s = -1 then .leaf (z :: a :: xs)
    else if s = 0 then .leaf (a :: xs)
    else (insertCut z xs).bind fun inserted => .leaf (a :: inserted)
/-- Sort and deduplicate the interior cuts after specialization. -/
def sortInterior {ι : Type*} : List (Expr ι) → SignTree ι (List (Expr ι))
  | [] => .leaf []
  | a :: xs => (sortInterior xs).bind fun sorted =>
    a.signTree.bind fun lo =>
      (1-a).signTree.bind fun hi =>
        if lo = 1 ∧ hi = 1 then insertCut a sorted else .leaf sorted
end
end MAIS.O45SymbolicCuts
end
/- Original source module MAISO45ClipBranch -/
section
open Set SignType
open MAIS.PolynomialBranches MAIS.O45ClippedArea MAIS.O45StripArithmetic MAIS.O45SymbolicCuts
namespace MAIS.O45ClipBranch
noncomputable section
structure Guard (ι : Type*) where
  a : Expr ι
  b : Expr ι
  c : Expr ι
  strict : Bool
def admissibleSign (lower : Bool) : SignType := if lower then 1 else -1
def Guard.bound {ι : Type*} (g : Guard ι) : Expr ι × Expr ι :=
  (-g.a / g.b, -g.c / g.b)
def lineAt {ι : Type*} (L : Expr ι × Expr ι) (mid : Expr ι) : Expr ι :=
  L.1 * mid + L.2
def selectBound {ι : Type*} (lower : Bool) (mid : Expr ι) :
    List (Guard ι) → (Expr ι × Expr ι) → SignTree ι (Expr ι × Expr ι)
  | [], best => .leaf best
  | g :: gs, best => g.b.signTree.bind fun slope =>
    if slope = admissibleSign lower then
      (lineAt g.bound mid - lineAt best mid).signTree.bind fun comparison =>
        selectBound lower mid gs (if comparison = admissibleSign lower then g.bound else best)
    else selectBound lower mid gs best
def checkVertical {ι : Type*} (mid : Expr ι) : List (Guard ι) → SignTree ι Bool
  | [] => .leaf true
  | g :: gs => g.b.signTree.bind fun slope =>
    if slope = 0 then
      (g.a * mid + g.c).signTree.bind fun s =>
        if (if g.strict then s = 1 else s ≠ -1) then checkVertical mid gs else .leaf false
    else checkVertical mid gs
def stripTree {ι : Type*} (gs : List (Guard ι)) (terms : List (Term ι))
    (left right : Expr ι) : SignTree ι (Expr ι) :=
  let mid := (left + right) / (1 + 1)
  (selectBound true mid gs (0,0)).bind fun L =>
    (selectBound false mid gs (0,1)).bind fun U =>
      (checkVertical mid gs).bind fun vertical =>
        if vertical then
          (lineAt U mid - lineAt L mid).signTree.bind fun height =>
            if height = -1 then .leaf 0 else .leaf (integrateTerms terms L U left right)
        else .leaf 0
def cuts {ι : Type*} (gs : List (Guard ι)) : SignTree ι (List (Expr ι)) :=
  sortInterior (candidateAbscissae (gs.map fun g => (g.a,g.b,g.c)))
def strips {ι : Type*} (gs : List (Guard ι)) (terms : List (Term ι))
    (left right : Expr ι) : List (Expr ι) → SignTree ι (Expr ι)
  | [] => stripTree gs terms left right
  | a :: xs => (stripTree gs terms left a).bind fun first =>
    (strips gs terms a right xs).bind fun more => .leaf (first + more)
/-- Symbolic integration of a polynomial restricted by finitely many affine
guards on the unit square. All decisions use polynomial signs. -/
def squareTree {ι : Type*} (gs : List (Guard ι)) (terms : List (Term ι)) : SignTree ι (Expr ι) :=
  (cuts gs).bind (strips gs terms 0 1)
/-- Flip an affine predicate, swapping its open and closed boundaries. -/
def Guard.complement {ι : Type*} (g : Guard ι) : Guard ι := ⟨-g.a, -g.b, -g.c, !g.strict⟩
def maskedGuards {ι α : Type*} [Fintype α] (guards : α → Guard ι)
    (mask : α → Bool) : List (Guard ι) :=
  (Finset.univ : Finset α).toList.map fun i => if mask i then guards i else (guards i).complement
/-- Evaluate the finite case distinction of the masked kernel integral in
the same arithmetic as the square subroutine. -/
def maskedSquareTree {ι α : Type*} [Fintype α] [DecidableEq α] (guards : α → Guard ι)
    (terms : (α → Bool) → List (Term ι)) : SignTree ι (Expr ι) :=
  (SignTree.sequenceFinite fun mask => squareTree (maskedGuards guards mask) (terms mask)).bind
    fun values => .leaf (sumList ((Finset.univ : Finset (α → Bool)).toList.map values))
end
end MAIS.O45ClipBranch
end
/- Original source module MAISO45AreaKernel -/
section
open MeasureTheory
open scoped Interval
open MAIS.O45 MAIS.O45Kernel MAIS.O45Integrals MAIS.O45ClippedArea MAIS.Planar
namespace MAIS.O45AreaKernel
noncomputable section
def branchOfMask (mask : Fin 6 → Bool) : Fin 4 :=
  if mask 0 = true ∧ mask 1 = true then 0
  else if mask 2 = true ∧ mask 3 = true then 1
  else if mask 4 = true ∧ mask 5 = true then 2
  else 3
section Symbolic
open MAIS.PolynomialBranches MAIS.O45StripArithmetic MAIS.O45ClipBranch
abbrev SymbolicPlane (κ : Type*) := Expr κ × Expr κ
def symbolicDot {κ : Type*} (u v : SymbolicPlane κ) : Expr κ := u.1*v.1 + u.2*v.2
def symbolicCross {κ : Type*} (u v : SymbolicPlane κ) : Expr κ := u.1*v.2 - u.2*v.1
def symbolicSectorGuard {κ ι : Type*} (D : ι → SymbolicPlane κ) (next : ι → ι)
    (σ η : Expr κ) (j : ι) (side : Bool) : Guard κ :=
  if side then ⟨-(D j).2*σ,(D j).1*η,0,false⟩
  else ⟨(D (next j)).2*σ,-(D (next j)).1*η,0,false⟩
def symbolicMargin {κ : Type*} (u : SymbolicPlane κ) (τ σ η : Expr κ) : Guard κ :=
  ⟨u.1*σ,u.2*η,-τ,false⟩
def symbolicDifference {κ : Type*} (ρ : Expr κ) (g k : Guard κ) : Guard κ :=
  ⟨ρ*g.a-k.a,ρ*g.b-k.b,ρ*g.c-k.c,false⟩
def symbolicOpposite {κ : Type*} (g : Guard κ) : Guard κ := ⟨-g.a,-g.b,-g.c,false⟩
def symbolicPairGuard {κ : Type*} (τ σ η : Expr κ) (u v : SymbolicPlane κ) (j : Fin 6) : Guard κ :=
  let P := symbolicMargin u τ σ η
  let R := symbolicMargin v τ σ η
  let ρ := symbolicDot u v
  match j.val with
  | 0 => symbolicOpposite P
  | 1 => symbolicOpposite R
  | 2 => P
  | 3 => symbolicDifference ρ P R
  | 4 => R
  | _ => symbolicDifference ρ R P
def symbolicQuadrantGuards {κ ι : Type*} (D : ι → SymbolicPlane κ) (next : ι → ι)
    (σ η τ : Expr κ) (i : ι) : (ι × Bool) ⊕ Fin 6 → Guard κ :=
  Sum.elim (fun q => symbolicSectorGuard D next σ η q.1 q.2)
    (symbolicPairGuard τ σ η (D i) (D (next i)))
def marginTerms {κ : Type*} (u : SymbolicPlane κ) (τ σ η : Expr κ) : List (Term κ) :=
  Terms.sub (Terms.mul (Terms.constant (u.1*σ)) Terms.first ++
    Terms.mul (Terms.constant (u.2*η)) Terms.second) (Terms.constant τ)
def gainTerms {κ : Type*} (ρ : Expr κ) (P R : List (Term κ)) (j : Fin 4) : List (Term κ) :=
  match j.val with
  | 0 => []
  | 1 => Terms.square P
  | 2 => Terms.square R
  | _ => Terms.mul (Terms.constant (1 / (1 - ρ*ρ)))
    (Terms.sub (Terms.square P) (Terms.mul (Terms.mul (Terms.constant ((1+1)*ρ)) P) R) ++ Terms.square R)
def densityTerms {κ : Type*} (s : Expr κ) : List (Term κ) :=
  let q := 1-s
  let one := Terms.constant 1
  Terms.mul (Terms.mul (Terms.constant q) (Terms.sub one (Terms.mul (Terms.constant q) Terms.first)))
    (Terms.mul (Terms.constant q) (Terms.sub one (Terms.mul (Terms.constant q) Terms.second)))
def axisTerms {κ : Type*} (s : Expr κ) (horizontal : Bool) : List (Term κ) :=
  let q := 1-s
  Terms.mul (Terms.constant (s*s)) (Terms.mul (Terms.constant q) (Terms.sub (Terms.constant 1)
    (Terms.mul (Terms.constant q) (if horizontal then Terms.first else Terms.second))))
def shortSectors {κ ι : Type*} [Fintype ι] (D : ι → SymbolicPlane κ) (next : ι → ι) :
    SignTree κ (ι → Bool) :=
  SignTree.sequenceFinite fun i => (symbolicCross (D i) (D (next i))).signTree.bind
    fun s => .leaf (decide (s ≠ -1))
def inMaskSector {ι : Type*} (short : ι → Bool) (mask : (ι × Bool) ⊕ Fin 6 → Bool) (i : ι) : Prop :=
  if short i then mask (.inl (i,true)) = true ∧ mask (.inl (i,false)) = true
  else mask (.inl (i,true)) = true ∨ mask (.inl (i,false)) = true
def weightedTerms {κ ι : Type*} [LinearOrder ι] (weight : List (Term κ)) (τ σ η : Expr κ)
    (D : ι → SymbolicPlane κ) (next : ι → ι) (short : ι → Bool) (i : ι)
    (mask : (ι × Bool) ⊕ Fin 6 → Bool) : List (Term κ) := by
  classical
  exact if inMaskSector short mask i ∧ ∀ j < i, ¬inMaskSector short mask j then
    Terms.mul weight (gainTerms (symbolicDot (D i) (D (next i))) (marginTerms (D i) τ σ η)
      (marginTerms (D (next i)) τ σ η) (branchOfMask (fun j => mask (.inr j)))) else []
def weightedTree {κ ι : Type*} [Fintype ι] [LinearOrder ι]
    (weight : List (Term κ)) (τ σ η : Expr κ)
    (D : ι → SymbolicPlane κ) (next : ι → ι) (i : ι) : SignTree κ (Expr κ) :=
  (shortSectors D next).bind fun short =>
    maskedSquareTree (symbolicQuadrantGuards D next σ η τ i)
      (weightedTerms weight τ σ η D next short i)
def quadrantTree {κ ι : Type*} [Fintype ι] [LinearOrder ι]
    (s τ σ η : Expr κ) (D : ι → SymbolicPlane κ) (next : ι → ι) (i : ι) : SignTree κ (Expr κ) :=
  weightedTree (densityTerms s) τ σ η D next i
def axisTree {κ ι : Type*} [Fintype ι] [LinearOrder ι]
    (s τ direction : Expr κ) (horizontal : Bool) (D : ι → SymbolicPlane κ) (next : ι → ι) (i : ι) :
    SignTree κ (Expr κ) :=
  let σ := if horizontal then direction else 0
  let η := if horizontal then 0 else direction
  weightedTree (axisTerms s horizontal) τ σ η D next i
def addTrees {κ : Type*} (a b : SignTree κ (Expr κ)) : SignTree κ (Expr κ) :=
  a.bind fun x => b.bind fun y => .leaf (x+y)
/-- Rational arithmetic and polynomial sign tests for the four axial and
four area contributions of one sector. -/
def evaluatedKernelTree {κ ι : Type*} [Fintype ι] [LinearOrder ι]
    (s τ : Expr κ) (D : ι → SymbolicPlane κ) (next : ι → ι) (i : ι) : SignTree κ (Expr κ) :=
  let axis direction horizontal := axisTree s τ direction horizontal D next i
  let area σ η := quadrantTree s τ σ η D next i
  addTrees (addTrees (addTrees (axis 1 true) (axis (-1) true)) (addTrees (axis 1 false) (axis (-1) false)))
    (addTrees (addTrees (area 1 1) (area 1 (-1))) (addTrees (area (-1) 1) (area (-1) (-1))))
end Symbolic
end
end MAIS.O45AreaKernel
end
/- Original source module MAISParametricPolynomials -/
section
open Polynomial SignType
open MAIS.PolynomialBranches
open scoped Polynomial
namespace MAIS.ParametricPolynomials
noncomputable section
abbrev Coefficients (ι : Type*) := List (Expr ι)
def add {ι : Type*} : Coefficients ι → Coefficients ι → Coefficients ι
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add p q
def neg {ι : Type*} (p : Coefficients ι) : Coefficients ι := p.map (-·)
def scale {ι : Type*} (a : Expr ι) (p : Coefficients ι) : Coefficients ι := p.map (a * ·)
def mul {ι : Type*} : Coefficients ι → Coefficients ι → Coefficients ι
  | [], _ => []
  | a :: p, q => add (scale a q) (0 :: mul p q)
def derivative {ι : Type*} : Coefficients ι → Coefficients ι
  | [] => []
  | _ :: p => add p (0 :: derivative p)
def monomial {ι : Type*} (n : ℕ) (a : Expr ι) : Coefficients ι :=
  List.replicate n 0 ++ [a]
/-- Inspect the leading nonzero coefficient at the given specialization. -/
def leading {ι : Type*} : Coefficients ι → SignTree ι (Option (ℕ × Expr ι))
  | [] => .leaf none
  | a :: p => (leading p).bind fun
    | some (n, c) => .leaf (some (n + 1, c))
    | none => a.signTree.bind fun s =>
      if s = 0 then .leaf none else .leaf (some (0, a))
def divModFuel {ι : Type*} : ℕ → Coefficients ι → Coefficients ι →
    SignTree ι (Coefficients ι × Coefficients ι)
  | 0, p, _ => .leaf ([], p)
  | fuel + 1, p, q => (leading q).bind fun
    | none => .leaf ([], p)
    | some (m, b) => (leading p).bind fun
      | none => .leaf ([], p)
      | some (n, a) =>
        if n < m then .leaf ([], p)
        else
          let term := monomial (n - m) (a / b)
          let residual := add p (neg (mul q term))
          (divModFuel fuel residual q).bind fun result =>
            .leaf (add term result.1, result.2)
/-- Long division after specialization, including a zero divisor. -/
def divMod {ι : Type*} (p q : Coefficients ι) :
    SignTree ι (Coefficients ι × Coefficients ι) :=
  divModFuel p.length p q
def gcdFuel {ι : Type*} : ℕ → Coefficients ι → Coefficients ι → SignTree ι (Coefficients ι)
  | 0, _, q => .leaf q
  | fuel + 1, p, q => (leading p).bind fun
    | none => .leaf q
    | some _ => (divMod q p).bind fun result => gcdFuel fuel result.2 p
def gcd {ι : Type*} (p q : Coefficients ι) : SignTree ι (Coefficients ι) :=
  gcdFuel p.length p q
def makeMonic {ι : Type*} (p : Coefficients ι) : SignTree ι (Coefficients ι) :=
  (leading p).bind fun
    | none => .leaf []
    | some (_, c) => .leaf (scale c⁻¹ p)
end
end MAIS.ParametricPolynomials
end
/- Original source module MAISSymmetricElimination -/
section
open Matrix QuadraticMap SignType
open MAIS.RealSignature
namespace MAIS.SymmetricElimination
/-- The ordered entry search used when every diagonal entry vanishes. -/
def indices (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i => (List.finRange n).map (i, ·)
/-- Move the chosen pivot index to the head of both dimensions. -/
def movePivot {K : Type*} {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (i : Fin (n + 1)) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  A.submatrix (Equiv.swap 0 i) (Equiv.swap 0 i)
/-- The remaining matrix after eliminating a nonzero first diagonal entry. -/
def schurComplement {K : Type*} [Sub K] [Mul K] [Div K] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : Matrix (Fin n) (Fin n) K :=
  fun i j => A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0
noncomputable section
end
end MAIS.SymmetricElimination
end
/- Original source module MAISParametricSignature -/
section
open Matrix SignType
open MAIS.PolynomialBranches MAIS.SymmetricElimination
namespace MAIS.ParametricSignature
noncomputable section
def firstNonzero {ι α : Type*} (entry : α → Expr ι) : List α → SignTree ι (Option α)
  | [] => .leaf none
  | i :: rest => (entry i).signTree.bind fun s =>
      if s = 0 then firstNonzero entry rest else .leaf (some i)
def addBasisVector {ι : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) (Expr ι))
    (i j : Fin n) : Matrix (Fin n) (Fin n) (Expr ι) :=
  fun k l => A k l + (if k = i then A j l else 0) + (if l = i then A k j else 0) +
    (if k = i ∧ l = i then A j j else 0)
def choosePivot {ι : Type*} {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Expr ι)) :
    SignTree ι (Option (Matrix (Fin (n + 1)) (Fin (n + 1)) (Expr ι))) :=
  (firstNonzero (fun i => A i i) (List.finRange (n + 1))).bind fun diagonal =>
    match diagonal with
    | some i => .leaf (some (movePivot A i))
    | none =>
      (firstNonzero (fun ij => A ij.1 ij.2) (indices (n + 1))).bind fun entry =>
        .leaf (entry.map fun (i, j) => movePivot (addBasisVector A i j) i)
/-- Compile the signature algorithm of a parameter-dependent matrix.
Every test in the output tree is a polynomial in the parameters. -/
def compileSignature {ι : Type*} : {n : ℕ} → Matrix (Fin n) (Fin n) (Expr ι) → SignTree ι ℤ
  | 0, _ => .leaf 0
  | _ + 1, A => (choosePivot A).bind fun
    | none => .leaf 0
    | some B => (B 0 0).signTree.bind fun s =>
      (compileSignature (schurComplement B)).bind fun t => .leaf ((s : ℤ) + t)
end
end MAIS.ParametricSignature
end
/- Original source module MAISPolynomialSigns -/
section
open Filter Polynomial Set
open scoped Polynomial
namespace MAIS.PolynomialSigns
noncomputable section
/-- Coefficients of the degree-two Lagrange indicator for one of the three
signs, in increasing degree order. -/
def indicatorCoeff : SignType → Fin 3 → ℚ
  | .zero => ![1, 0, -1]
  | .neg => ![0, -1 / 2, 1 / 2]
  | .pos => ![0, 1 / 2, 1 / 2]
end
end MAIS.PolynomialSigns
end
/- Original source module MAISParametricElimination -/
section
open Polynomial SignType
open MAIS.PolynomialBranches MAIS.ParametricPolynomials MAIS.ParametricSignature
open MAIS.PolynomialSigns MAIS.HermiteQuery
open MAIS.RealSignature MAIS.SymmetricElimination
open scoped Polynomial
namespace MAIS.ParametricElimination
noncomputable section
def chooseFactor {ι : Type*} (p : Coefficients ι) : SignTree ι (Coefficients ι) :=
  (leading p).bind fun
    | none => .leaf [1]
    | some (n, _) => .leaf (if n ≠ 0 then p else [1])
def cuttingTree {ι : Type*} : {n : ℕ} → (Fin n → Coefficients ι) → SignTree ι (Coefficients ι)
  | 0, _ => .leaf [1]
  | _ + 1, p => (chooseFactor (p 0)).bind fun first =>
    (cuttingTree fun i => p i.succ).bind fun rest => .leaf (mul first rest)
def rawTestTree {ι : Type*} {n : ℕ} (p : Fin n → Coefficients ι) : SignTree ι (Coefficients ι) :=
  (cuttingTree p).bind fun cutting =>
    let d := ParametricPolynomials.derivative cutting
    (leading d).bind fun
      | none => .leaf cutting
      | some _ => .leaf (mul cutting d)
def testTree {ι : Type*} {n : ℕ} (p : Fin n → Coefficients ι) : SignTree ι (Coefficients ι) :=
  (rawTestTree p).bind fun raw =>
    (gcd raw (ParametricPolynomials.derivative raw)).bind fun divisor =>
      (divMod raw divisor).bind fun result => makeMonic result.1
def sumExprs {ι : Type*} : {n : ℕ} → (Fin n → Expr ι) → Expr ι
  | 0, _ => 0
  | _ + 1, f => f 0 + sumExprs (fun i => f i.succ)
def remainderCoeffTree {ι : Type*} (q g : Coefficients ι) (k : ℕ) : SignTree ι (Expr ι) :=
  (divMod g q).bind fun result => .leaf (result.2[k]?.getD 0)
def matrixTree {ι : Type*} (q g : Coefficients ι) (n : ℕ) :
    SignTree ι (Matrix (Fin n) (Fin n) (Expr ι)) :=
  SignTree.sequenceFin fun i =>
    SignTree.sequenceFin fun j =>
      (SignTree.sequenceFin fun k : Fin n =>
        remainderCoeffTree q (mul g (ParametricPolynomials.monomial (i.val + j.val + k.val) 1))
          k.val).bind fun terms => .leaf (sumExprs terms)
def queryTree {ι : Type*} (q g : Coefficients ι) : SignTree ι ℤ :=
  (leading q).bind fun
    | none => .leaf 0
    | some (n, _) => (matrixTree q g n).bind compileSignature
def powExpr {ι : Type*} (a : Expr ι) : ℕ → Expr ι
  | 0 => 1
  | n + 1 => a * powExpr a n
def endSignTree {ι : Type*} (p : Coefficients ι) (right : Bool) : SignTree ι SignType :=
  (leading p).bind fun
    | none => .leaf 0
    | some (n, c) => (c * powExpr (if right then 1 else -1) n).signTree
def powPoly {ι : Type*} (p : Coefficients ι) : ℕ → Coefficients ι
  | 0 => [1]
  | n + 1 => mul p (powPoly p n)
def prodPoly {ι : Type*} : {n : ℕ} → (Fin n → Coefficients ι) → Coefficients ι
  | 0, _ => [1]
  | _ + 1, p => mul (p 0) (prodPoly fun i => p i.succ)
/-- Eliminate one real variable while leaving the parameters symbolic.
The output contains only parameter polynomial sign branches. -/
def compileExists {ι : Type*} {n : ℕ} (p : Fin n → Coefficients ι)
    (accepts : (Fin n → SignType) → Bool) : SignTree ι Bool :=
  (SignTree.sequenceFin fun i => endSignTree (p i) false).bind fun left =>
    (SignTree.sequenceFin fun i => endSignTree (p i) true).bind fun right =>
      (testTree p).bind fun q =>
        (SignTree.sequenceFinite fun powers : Fin n → Fin 3 =>
          queryTree q (prodPoly fun i => powPoly (p i) (powers i).val)).bind fun queries =>
            .leaf (decide (accepts left ∨ accepts right ∨
              ∃ target, accepts target ∧
                0 < ∑ powers : Fin n → Fin 3,
                  (∏ i, indicatorCoeff (target i) (powers i)) * (queries powers : ℚ)))
end
end MAIS.ParametricElimination
end
/- Original source module MAISRealQuantifierElimination -/
section
open SignType Filter Set
open scoped Topology Polynomial
open MAIS.PolynomialBranches MAIS.ParametricPolynomials MAIS.ParametricElimination MAIS.PolynomialSigns
open scoped Polynomial
namespace MAIS.RealQuantifierElimination
noncomputable section
def tests {ι : Type*} : SignTree ι Bool → List (MvPolynomial ι ℚ)
  | .leaf _ => []
  | .test p next => p :: (tests (next (-1)) ++ tests (next 0) ++ tests (next 1))
def runWithSigns {ι : Type*} (s : MvPolynomial ι ℚ → SignType) : SignTree ι Bool → Bool
  | .leaf b => b
  | .test p next => runWithSigns s (next (s p))
def indexedSigns {ι : Type*} (l : List (MvPolynomial ι ℚ))
    (s : Fin l.length → SignType) (p : MvPolynomial ι ℚ) : SignType := by
  classical
  exact if h : p ∈ l then s ⟨l.idxOf p, List.idxOf_lt_length_iff.mpr h⟩ else 0
def splitPolynomial {ι : Type*} (p : MvPolynomial (Option ι) ℚ) : Coefficients ι :=
  let q := MvPolynomial.optionEquivLeft ℚ ι p
  List.ofFn fun i : Fin (q.natDegree + 1) => Expr.polynomial (q.coeff i.val)
/-- Project the accepted set along one real coordinate. -/
def project {ι : Type*} (t : SignTree (Option ι) Bool) : SignTree ι Bool :=
  compileExists (fun i : Fin (tests t).length => splitPolynomial ((tests t).get i))
    (fun s => runWithSigns (indexedSigns (tests t) s) t)
/-- Formulas of ordered rings with rational coefficients. The parameters
are indexed by `ι`; a bound variable extends this type with `none`. -/
inductive Formula : Type u → Type (u + 1)
  | constant {ι : Type u} (b : Bool) : Formula ι
  | atom {ι : Type u} (p : MvPolynomial ι ℚ) (s : SignType) : Formula ι
  | not {ι : Type u} (body : Formula ι) : Formula ι
  | and {ι : Type u} (left right : Formula ι) : Formula ι
  | exists_ {ι : Type u} (body : Formula (Option ι)) : Formula ι
namespace Formula
def forall_ {ι : Type u} (body : Formula (Option ι)) : Formula ι := .not (.exists_ (.not body))
/-- Substitute free variable names, preserving every bound coordinate. -/
def rename {ι κ : Type u} (substitute : ι → κ) : Formula ι → Formula κ
  | .constant b => .constant b
  | .atom p s => .atom (MvPolynomial.rename substitute p) s
  | .not f => .not (f.rename substitute)
  | .and f g => .and (f.rename substitute) (g.rename substitute)
  | .exists_ f => .exists_ (f.rename (Option.map substitute))
/-- Conjoin one formula per element of a finite type. -/
def allFinite {ι : Type u} {α : Type*} [Fintype α] (f : α → Formula ι) : Formula ι :=
  (Finset.univ : Finset α).toList.foldr (fun a acc => .and (f a) acc) (.constant true)
/-- Disjoin one formula per element of a finite type. -/
def anyFinite {ι : Type u} {α : Type*} [Fintype α] (f : α → Formula ι) : Formula ι :=
  .not (allFinite fun a => .not (f a))
/-- Reindex a leading real variable so it can be bound by `Formula.exists_`. -/
def leadingVariable {ι : Type u} {n : ℕ} : Fin (n + 1) ⊕ ι → Option (Fin n ⊕ ι) :=
  Sum.elim (Fin.cases none (some ∘ Sum.inl)) (some ∘ Sum.inr)
/-- Quantify a finite vector of reals, retaining the other coordinates. -/
def existsFin {ι : Type u} : {n : ℕ} → Formula (Fin n ⊕ ι) → Formula ι
  | 0, f => f.rename (Sum.elim Fin.elim0 id)
  | _ + 1, f => existsFin (.exists_ (f.rename leadingVariable))
/-- Expand a finite sign computation into an equivalent formula. -/
def ofSignTree {ι : Type u} : SignTree ι Bool → Formula ι
  | .leaf b => .constant b
  | .test p next => anyFinite fun s : SignType => .and (.atom p s) (ofSignTree (next s))
/-- Compile a real formula into a quantifier-free tree of polynomial signs. -/
def eliminate {ι : Type u} : Formula ι → SignTree ι Bool
  | .constant b => .leaf b
  | .atom p s => .test p fun actual => .leaf (actual == s)
  | .not f => f.eliminate.bind fun v => .leaf (!v)
  | .and f g => f.eliminate.bind fun v => g.eliminate.bind fun w => .leaf (v && w)
  | .exists_ f => project f.eliminate
end Formula
end
end MAIS.RealQuantifierElimination
end
/- Original source module MAISO45RecoveryDecision -/
section
open MAIS.O45 MAIS.O45OptimalDictionaries MAIS.RealQuantifierElimination
open MAIS.PolynomialBranches MvPolynomial SignType
namespace MAIS.O45RecoveryDecision
/-- The outer comparison in the O45 recovery test. The formulas supplied
for the two lists each use one free coordinate for their queried gain. -/
noncomputable def recoveryFormula {ι : Type*} (A B : Formula (Option ι)) : Formula ι :=
  .exists_ (.and A (.and (.not (.exists_
    (.and (A.rename fun j => j.elim none (fun i => some (some i)))
      (.atom (X none - X (some none)) 1)))) (.not B)))
section DictionaryFormulas
noncomputable section
/-- The original sparsity, coding penalty and cosine tolerance, in order. -/
abbrev Parameters := Fin 3
/-- Free coordinates for both rows of a dictionary and the four real
parameters, including the gain in the first option coordinate. -/
abbrev DictionaryVariables (d : ℕ) := Fin d ⊕ (Fin d ⊕ Option Parameters)
def recoveryParameters (S τ ε : ℝ) : Parameters → ℝ := ![S, τ, ε]
abbrev ParameterPolynomial (d : ℕ) := MvPolynomial (DictionaryVariables d) ℚ
def coordX {d : ℕ} (i : Fin d) : ParameterPolynomial d := X (.inl i)
def coordY {d : ℕ} (i : Fin d) : ParameterPolynomial d := X (.inr (.inl i))
def unitFormula {d : ℕ} (i : Fin d) : Formula (DictionaryVariables d) :=
  .atom (coordX i ^ 2 + coordY i ^ 2 - 1) 0
def separateFormula {d : ℕ} (i j : Fin d) : Formula (DictionaryVariables d) :=
  if i = j then .constant true
  else .not (.and (.atom (coordX i - coordX j) 0) (.atom (coordY i - coordY j) 0))
def dictionaryFormula (d : ℕ) : Formula (DictionaryVariables d) :=
  .and (.allFinite unitFormula) (.allFinite fun i => .allFinite fun j => separateFormula i j)
def axisProjection {d : ℕ} (e : Fin 4) (i : Fin d) : ParameterPolynomial d :=
  ![coordX i, -coordX i, coordY i, -coordY i] e
def edgeFormula {d : ℕ} (e : Fin 4) (i : Fin d) : Formula (DictionaryVariables d) :=
  .not (.atom (axisProjection e i - (1 - X (.inr (.inr (some 2))))) (-1))
def matchingFormula (d : ℕ) : Formula (DictionaryVariables d) :=
  .anyFinite fun f : Fin 4 → Fin d =>
    if Function.Injective f then .allFinite fun e => edgeFormula e (f e) else .constant false
/-- The attainable gain predicate, supplied with a formula for population
gain on dictionaries of distinct unit atoms. -/
def attainableFormula {d : ℕ} (graph : Formula (DictionaryVariables d)) : Formula (Option Parameters) :=
  .existsFin (.existsFin (.and (dictionaryFormula d) graph))
/-- The obstructed gain predicate uses the same graph and keeps only the
dictionaries without a recovery matching. -/
def obstructedFormula {d : ℕ} (graph : Formula (DictionaryVariables d)) : Formula (Option Parameters) :=
  attainableFormula (.and graph (.not (matchingFormula d)))
/-- Turn finite rational arithmetic for the gain into a polynomial graph. -/
def gainGraph {d : ℕ} (tree : SignTree (DictionaryVariables d) (Expr (DictionaryVariables d))) :
    Formula (DictionaryVariables d) :=
  .ofSignTree (tree.bind fun value =>
    ((value - .polynomial (X (.inr (.inr none)))).signTree).bind fun s =>
      .leaf (s == 0))
/-- The polynomial test rejects at and above the gain cutoff. -/
def dictionaryRecoveryFormula {d : ℕ} (graph : Formula (DictionaryVariables d)) : Formula Parameters :=
  .and (.atom (2 - X 1 ^ 2) 1) (recoveryFormula (attainableFormula graph) (obstructedFormula graph))
end
end DictionaryFormulas
end MAIS.O45RecoveryDecision
end
/- Original source module MAISO45GainGraph -/
section
open MAIS.O45 MAIS.O45CyclicCover MAIS.O45AreaKernel
open MAIS.O45RecoveryDecision MAIS.RealQuantifierElimination
open MAIS.PolynomialBranches MAIS.O45StripArithmetic MvPolynomial SignType
namespace MAIS.O45GainGraph
noncomputable section
def dirX {d : ℕ} (i : Fin d) : MvPolynomial (DictionaryVariables d) ℚ := X (.inl i)
def dirY {d : ℕ} (i : Fin d) : MvPolynomial (DictionaryVariables d) ℚ := X (.inr (.inl i))
def crossPolynomial {d : ℕ} (u v : Fin d) : MvPolynomial (DictionaryVariables d) ℚ :=
  dirX u * dirY v - dirY u * dirX v
def weakPositive {ι : Type*} (p : MvPolynomial ι ℚ) : Formula ι := .not (.atom p (-1))
def weakNegative {ι : Type*} (p : MvPolynomial ι ℚ) : Formula ι := .not (.atom p 1)
def either {ι : Type*} (a b : Formula ι) : Formula ι := .not (.and (.not a) (.not b))
def outsideFormula {d : ℕ} (u v w : Fin d) : Formula (DictionaryVariables d) :=
  let short := weakPositive (crossPolynomial u v)
  let a := weakNegative (crossPolynomial u w)
  let b := weakNegative (crossPolynomial w v)
  either (.and short (either a b)) (.and (.not short) (.and a b))
abbrev WithPoint (d : ℕ) := Option (Option (DictionaryVariables d))
abbrev PointPolynomial (d : ℕ) := MvPolynomial (WithPoint d) ℚ
def liftedPolynomial {d : ℕ} (p : MvPolynomial (DictionaryVariables d) ℚ) :
    PointPolynomial d := rename (fun i => some (some i)) p
def pointCross {d : ℕ} (u : Fin d) : PointPolynomial d :=
  liftedPolynomial (dirX u) * X none - liftedPolynomial (dirY u) * X (some none)
def insideFormula {d : ℕ} (u v : Fin d) : Formula (WithPoint d) :=
  let short := weakPositive (liftedPolynomial (crossPolynomial u v))
  let a := weakPositive (pointCross u)
  let b := weakNegative (pointCross v)
  either (.and short (.and a b)) (.and (.not short) (either a b))
def coverFormula {d : ℕ} (next : Fin d → Fin d) : Formula (DictionaryVariables d) :=
  .forall_ (.forall_ (.anyFinite fun i => insideFormula i (next i)))
def cyclicCoverFormula {d : ℕ} (next : Fin d → Fin d) : Formula (DictionaryVariables d) :=
  .and (.allFinite fun i => .constant (decide (i ≠ next i)))
    (.and (.allFinite fun i => .allFinite fun j => outsideFormula i (next i) j) (coverFormula next))
/-- Use any valid covering successor. The validity test uses polynomial
determinants, including the semicircle and all boundary rays. -/
def assembleGainGraph {d : ℕ} (sumGraph : (Fin d → Fin d) → Formula (DictionaryVariables d)) :
    Formula (DictionaryVariables d) :=
  .anyFinite fun next => .and (cyclicCoverFormula next) (sumGraph next)
def symbolicDictionary (d : ℕ) (i : Fin d) : SymbolicPlane (DictionaryVariables d) :=
  (.polynomial (dirX i), .polynomial (dirY i))
def symbolicSparsity (d : ℕ) : Expr (DictionaryVariables d) :=
  .polynomial (X (.inr (.inr (some 0))))
def symbolicPenalty (d : ℕ) : Expr (DictionaryVariables d) :=
  .polynomial (X (.inr (.inr (some 1))))
def sumKernelTree {d : ℕ} (next : Fin d → Fin d) : SignTree (DictionaryVariables d) (Expr (DictionaryVariables d)) :=
  (SignTree.sequenceFinite fun i =>
    evaluatedKernelTree (symbolicSparsity d) (symbolicPenalty d) (symbolicDictionary d) next i).bind fun values =>
    .leaf (sumList ((Finset.univ : Finset (Fin d)).toList.map values))
/-- A polynomial formula for the complete gain graph of the original
physical dictionary. It uses the finite vertical-slicing route. -/
def dictionaryGainGraph (d : ℕ) : Formula (DictionaryVariables d) :=
  assembleGainGraph fun next => gainGraph (sumKernelTree next)
end
end MAIS.O45GainGraph
end
/- Original source module MAISClipping -/
section
open MeasureTheory Set
open scoped Interval
namespace MAIS
noncomputable section
def relu (x : ℝ) : ℝ := max 0 x
end
end MAIS
end
/- Original source module MAISAlignmentFrontier -/
section
open MeasureTheory Set
open scoped BigOperators Interval
namespace MAIS.AlignmentFrontier
noncomputable section
/-- The sparse-uniform law, with Lebesgue mass one on the closed unit interval. -/
def coordinateLaw (s : ℝ) : Measure ℝ :=
  ENNReal.ofReal s • Measure.dirac 0 +
    ENNReal.ofReal (1 - s) • (volume.restrict (Icc 0 1))
end
end MAIS.AlignmentFrontier
end
/- Original source module MAISPhaseSymmetry -/
section
open MeasureTheory Set Filter
open scoped Topology
namespace MAIS.PhaseSymmetry
noncomputable section
open AlignmentFrontier (coordinateLaw)
/-- Independent sparse-uniform inputs for the two coordinates. -/
def featureLaw (S : ℝ) : Measure (ℝ × ℝ) :=
  (coordinateLaw S).prod (coordinateLaw S)
def preactivation (a c b : ℝ) (p : ℝ × ℝ) : ℝ := a * p.1 + c * p.2 + b
def output (a c b : ℝ) (p : ℝ × ℝ) : ℝ := relu (preactivation a c b p)
def rowError (a c b : ℝ) (p : ℝ × ℝ) : ℝ := output a c b p - p.1
/-- The unweighted risk of a row, with its target coordinate written first. -/
def rowRisk (S a c b : ℝ) : ℝ := ∫ p, rowError a c b p ^ 2 ∂featureLaw S
/-- Tied one-hidden-unit risk with two freely varying biases and off-diagonal penalty.
The second risk writes the coordinates in reverse order, using exchange of the identical laws. -/
def objective (S I penalty w₁ w₂ b₁ b₂ : ℝ) : ℝ :=
  rowRisk S (w₁ ^ 2) (w₁ * w₂) b₁ + I * rowRisk S (w₂ ^ 2) (w₁ * w₂) b₂ +
    2 * penalty * (w₁ * w₂) ^ 2
/-- The global inequality allows all real tied weights and both biases. -/
def GloballyMinimizes (S I penalty w₁ w₂ b₁ b₂ : ℝ) : Prop :=
  ∀ v₁ v₂ d₁ d₂ : ℝ,
    objective S I penalty w₁ w₂ b₁ b₂ ≤ objective S I penalty v₁ v₂ d₁ d₂
end
end MAIS.PhaseSymmetry
end
/- Original source module MAISO45Transfer -/
section
open MeasureTheory Set Filter
open scoped Interval
open MAIS.PhaseSymmetry
open MAIS.AlignmentFrontier (coordinateLaw)
namespace MAIS.O45Transfer
noncomputable section
/-- The optimal gain is the largest reduction of penalized squared error over
nonnegative codes. The scalar formula below proves attainment as well. -/
def scalarDictionaryGain {ι : Type*} [Fintype ι] (τ : ℝ) (D : ι → ℝ) (h : ℝ) : ℝ :=
  sSup {g | ∃ z : ι → ℝ, (∀ i, 0 ≤ z i) ∧ O45.scalarCodeGain τ D h z = g}
/-- Population scalar interpreter gain for the tied training weights. -/
def scalarInterpreterObjective {ι : Type*} [Fintype ι] (S τ w₁ w₂ : ℝ)
    (D : ι → ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, scalarDictionaryGain τ D (w₁ * p.1 + w₂ * p.2) ∂featureLaw S
/-- A feasible scalar dictionary maximizing population gain. -/
def OptimalScalarInterpreter {ι : Type*} [Fintype ι] (S τ w₁ w₂ : ℝ)
    (D : ι → ℝ) : Prop :=
  (∀ i, |D i| ≤ 1) ∧ ∀ E : ι → ℝ, (∀ i, |E i| ≤ 1) →
    scalarInterpreterObjective S τ w₁ w₂ E ≤ scalarInterpreterObjective S τ w₁ w₂ D
end
end MAIS.O45Transfer
namespace MAIS.O45Transfer
open MAIS.PhaseSymmetry MeasureTheory Set
noncomputable section
theorem paper_transfer_witness :
    (∃ w₁ w₂ b₁ b₂ : ℝ, GloballyMinimizes (1 / 100) 1 1 w₁ w₂ b₁ b₂) ∧
    (∃ w₁ w₂ b₁ b₂ : ℝ, GloballyMinimizes (1 / 100) 1 0 w₁ w₂ b₁ b₂) ∧
    (∀ w₁ w₂ b₁ b₂ : ℝ, GloballyMinimizes (1 / 100) 1 1 w₁ w₂ b₁ b₂ →
      (∃ D : Fin 3 → ℝ, OptimalScalarInterpreter (1 / 100) (19 / 20) w₁ w₂ D) ∧
      ∀ D : Fin 3 → ℝ, OptimalScalarInterpreter (1 / 100) (19 / 20) w₁ w₂ D →
        Palomar.O45.ScalarCos (1 / 4) w₁ w₂ D) ∧
    (∀ w₁ w₂ b₁ b₂ : ℝ, GloballyMinimizes (1 / 100) 1 0 w₁ w₂ b₁ b₂ →
      ∃ D : Fin 3 → ℝ, OptimalScalarInterpreter (1 / 100) (19 / 20) w₁ w₂ D ∧
        ¬ Palomar.O45.ScalarCos (1 / 4) w₁ w₂ D) := by
  sorry
end
end MAIS.O45Transfer
end
/- Original source module O45NormalizedDecision -/
section
open MAIS.O45 MAIS.O45OptimalDictionaries MAIS.O45RecoveryDecision MAIS.RealQuantifierElimination
namespace MAIS.O45GainGraph
noncomputable section
theorem paper_antipodalRecovery_decide {d : ℕ} {S τ ε : ℝ}
    (hd : 4 ≤ d) (hS : 0 < S) (hS' : S < 1) (hτ : 0 < τ) (hε : ε < 1) :
    (dictionaryRecoveryFormula (dictionaryGainGraph d)).eliminate.run (recoveryParameters S τ ε) = true ↔
      ∀ D : Fin d → Plane, admissible D →
      (∀ E : Fin d → Plane, admissible E → populationGain S τ E ≤ populationGain S τ D) →
      Palomar.O45.Cos ε D := by
  sorry
end
end MAIS.O45GainGraph
end
