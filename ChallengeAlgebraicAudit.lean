module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Sign.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.Logic.Equiv.List
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Topology.Algebra.Polynomial

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ProbabilityTheory
open scoped RealInnerProductSpace NNReal
namespace Dictionary

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- The unit sphere, used for a dictionary column. -/
abbrev Dir (E : Type*) [NormedAddCommGroup E] := ↥(Metric.sphere (0:E) 1)
/-- An indexed dictionary of unit columns. -/
abbrev Dict (E : Type*) [NormedAddCommGroup E] (m : ℕ) := Fin m → Dir E
/-- A real coefficient vector; individual coding claims impose nonnegativity. -/
abbrev Code (m : ℕ) := Fin m → ℝ
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}
/-- The linear synthesis of a coefficient vector in the dictionary. -/
def fit (U : Dict E m) (z : Code m) : E := ∑ i, z i • (U i : E)
/-- The sum of the code coordinates; on nonnegative codes this is the ℓ₁ penalty. -/
def mass (z : Code m) : ℝ := ∑ i, z i
/-- Half the squared reconstruction error plus the linear sparsity penalty. -/
def cost (lam : ℝ) (y : E) (U : Dict E m) (z : Code m) : ℝ :=
  ‖y - fit U z‖ ^ 2 / 2 + lam * mass z
/-- The infimum of the coding cost over nonnegative coefficients. -/
def loss (lam : ℝ) (y : E) (U : Dict E m) : ℝ :=
  sInf (cost lam y U '' Ici 0)
/-- A nonnegative coefficient vector attaining the coding infimum. -/
def Minimizes (lam : ℝ) (y : E) (U : Dict E m) (z : Code m) : Prop :=
  0 ≤ z ∧ cost lam y U z = loss lam y U
end
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
/-- Integrate coding loss against the input measure. In the six finite-data
theorems this is an unnormalized sum weighted by singleton masses. Scaling all
masses by a nonnegative constant scales the minimum by the same factor.
With zero measure the minimum is zero, every dictionary is optimal and no
column is live. -/
def objective (lam : ℝ) (μ : Measure E) (U : Dict E m) : ℝ :=
  ∫ y, loss lam y U ∂μ
/-- Global population optimality against all dictionaries of the same width. -/
def Optimal (lam : ℝ) (μ : Measure E) (U : Dict E m) : Prop :=
  ∀ V : Dict E m, objective lam μ U ≤ objective lam μ V
/-- The slot receives positive weight in some minimizing code on each datum of a measurable positive-mass set. -/
def Live (lam : ℝ) (μ : Measure E) (U : Dict E m) (j : Fin m) : Prop :=
  ∃ A : Set E, MeasurableSet A ∧ 0 < μ A ∧ ∀ y ∈ A, ∃ z, Minimizes lam y U z ∧ 0 < z j
end
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}
open scoped Classical
variable {A : Finset (Dir E)} {V : Dict E m} {ε : ℝ}
/-- A permutation matches all dictionary columns to the prescribed inner-product tolerance. -/
def Recovers (V U : Dict E m) (ε : ℝ) :=
  ∃ τ : Equiv.Perm (Fin m), ∀ i, 1 - ε ≤ ⟪(U (τ i) : E), (V i : E)⟫
end
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}
variable {u v : Dir E} {ε δ : ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
/-- A combination within distance ε. The real margin δ bounds each coefficient
from below and both inner products with w from above by 1 - δ. Only δ > 0
forces positive contributions and separation from both original vectors.
At δ = ε = 0 the choice w = u, a = 1 and b = 0 qualifies. -/
def Merges (u v w : Dir E) (ε δ : ℝ) :=
  (∃ a b : ℝ, δ ≤ a ∧ δ ≤ b ∧ dist (w:E) (a • (u:E) + b • (v:E)) ≤ ε) ∧
    ⟪(w:E),(u:E)⟫ ≤ 1 - δ ∧ ⟪(w:E),(v:E)⟫ ≤ 1 - δ
/-- A live column meets the merge test for distinct indices i < k.
The target vectors at those two indices can coincide. -/
def LiveMerge (lam : ℝ) (μ : Measure E) (V U : Dict E m) (ε δ : ℝ) :=
  ∃ j, Live lam μ U j ∧ ∃ i k, i < k ∧ Merges (V i) (V k) (U j) ε δ
end
end Dictionary

/- Original statement definitions: MAISPolynomialBranchesDefinitions -/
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
theorem runRealCharZeroCanonical : CharZero ℝ :=
  @IsStrictOrderedRing.toCharZero ℝ (@Ring.toSemiring ℝ Real.instRing)
    Real.partialOrder Real.instIsStrictOrderedRing

def run {ι α : Type*} (x : ι → ℝ) : SignTree ι α → α :=
  letI : Algebra ℚ ℝ := @DivisionRing.toRatAlgebra ℝ Real.instDivisionRing runRealCharZeroCanonical
  SignTree.rec (motive := fun _ => α) id
    (fun p _ values => values (sign (MvPolynomial.aeval x p)))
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
/-- A numerator and denominator of a symbolic rational expression. -/
structure Fraction (ι : Type*) where
  num : MvPolynomial ι ℚ
  den : MvPolynomial ι ℚ
def fractionTree {ι : Type*} : Expr ι → SignTree ι (Fraction ι) :=
  Expr.rec (motive := fun _ => SignTree ι (Fraction ι))
    (fun p => .leaf ⟨p, 1⟩)
    (fun _ _ ta tb => ta.bind fun f => tb.bind fun g =>
      .leaf ⟨f.num * g.den + g.num * f.den, f.den * g.den⟩)
    (fun _ ta => ta.bind fun f => .leaf ⟨-f.num, f.den⟩)
    (fun _ _ ta tb => ta.bind fun f => tb.bind fun g =>
      .leaf ⟨f.num * g.num, f.den * g.den⟩)
    (fun _ ta => ta.bind fun f =>
      .test f.num fun s => if s = 0 then .leaf ⟨0, 1⟩ else .leaf ⟨f.den, f.num⟩)
/-- Compile a sign of an arithmetic expression into parameter polynomial tests. -/
def signTree {ι : Type*} (a : Expr ι) : SignTree ι SignType :=
  (fractionTree a).bind fun f => .test (f.num * f.den) .leaf
end Expr
end
end MAIS.PolynomialBranches
end

/- Original statement definitions: MAISParametricPolynomials -/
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
def derivative {ι : Type*} : Coefficients ι → Coefficients ι :=
  List.rec (motive := fun _ => Coefficients ι) [] (fun _ p dp => add p (0 :: dp))

def monomial {ι : Type*} (n : ℕ) (a : Expr ι) : Coefficients ι :=
  List.replicate n 0 ++ [a]
/-- Inspect the leading nonzero coefficient at the given specialization. -/
def leading {ι : Type*} : Coefficients ι → SignTree ι (Option (ℕ × Expr ι)) :=
  List.rec (motive := fun _ => SignTree ι (Option (ℕ × Expr ι))) (.leaf none)
    (fun a _ prev => prev.bind fun op =>
      op.elim (a.signTree.bind fun s => if s = 0 then .leaf none else .leaf (some (0, a)))
        (fun nc => .leaf (some (nc.1 + 1, nc.2))))

def divModFuel {ι : Type*} : ℕ → Coefficients ι → Coefficients ι →
    SignTree ι (Coefficients ι × Coefficients ι) :=
  Nat.rec (motive := fun _ => Coefficients ι → Coefficients ι →
      SignTree ι (Coefficients ι × Coefficients ι))
    (fun p _ => .leaf ([], p))
    (fun _ ih p q => (leading q).bind fun oq =>
      oq.elim (.leaf ([], p)) fun mb =>
        (leading p).bind fun op =>
          op.elim (.leaf ([], p)) fun na =>
            if na.1 < mb.1 then .leaf ([], p)
            else
              let term := monomial (na.1 - mb.1) (na.2 / mb.2)
              let residual := add p (neg (mul q term))
              (ih residual q).bind fun result => .leaf (add term result.1, result.2))

/-- Long division after specialization, including a zero divisor. -/
def divMod {ι : Type*} (p q : Coefficients ι) :
    SignTree ι (Coefficients ι × Coefficients ι) :=
  divModFuel p.length p q
def gcdFuel {ι : Type*} : ℕ → Coefficients ι → Coefficients ι → SignTree ι (Coefficients ι) :=
  Nat.rec (motive := fun _ => Coefficients ι → Coefficients ι → SignTree ι (Coefficients ι))
    (fun _ q => .leaf q)
    (fun _ ih p q => (leading p).bind fun op =>
      op.elim (.leaf q) (fun _ => (divMod q p).bind fun result => ih result.2 p))

def gcd {ι : Type*} (p q : Coefficients ι) : SignTree ι (Coefficients ι) :=
  gcdFuel p.length p q
def makeMonic {ι : Type*} (p : Coefficients ι) : SignTree ι (Coefficients ι) :=
  (leading p).bind (fun o => o.elim (SignTree.leaf []) (fun z => SignTree.leaf (scale (z.2)⁻¹ p)))
end
end MAIS.ParametricPolynomials
end

/- Original statement definitions: MAISSymmetricElimination -/
section
open Matrix QuadraticMap SignType
namespace MAIS.SymmetricElimination
/-- The ordered entry search used when every diagonal entry vanishes. -/
def indices (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i => (List.finRange n).map (i, ·)
/-- Move the chosen pivot index to the head of both dimensions. -/
def movePivot {K : Type*} {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (i : Fin (n + 1)) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  let first : Fin (n + 1) := @OfNat.ofNat (Fin (n + 1)) 0 (@Fin.instOfNat (n + 1) (@Nat.instNeZeroSucc n) 0)
  A.submatrix (Equiv.swap first i) (Equiv.swap first i)
/-- The remaining matrix after eliminating a nonzero first diagonal entry. -/
def schurComplement {K : Type*} [Sub K] [Mul K] [Div K] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : Matrix (Fin n) (Fin n) K :=
  let first : Fin (n + 1) := @OfNat.ofNat (Fin (n + 1)) 0 (@Fin.instOfNat (n + 1) (@Nat.instNeZeroSucc n) 0)
  fun i j => A i.succ j.succ - A i.succ first * A first j.succ / A first first
noncomputable section
end
end MAIS.SymmetricElimination
end

/- Original statement definitions: MAISParametricSignature -/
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

/- Original statement definitions: MAISPolynomialSigns -/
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

/- Original statement definitions: MAISParametricElimination -/
section
open Polynomial SignType
open MAIS.PolynomialBranches MAIS.ParametricPolynomials MAIS.ParametricSignature
open MAIS.PolynomialSigns
open MAIS.SymmetricElimination
open scoped Polynomial
namespace MAIS.ParametricElimination
noncomputable section
def chooseFactor {ι : Type*} (p : Coefficients ι) : SignTree ι (Coefficients ι) :=
  (leading p).bind (fun o => o.elim (SignTree.leaf [1]) (fun z => SignTree.leaf (if z.1 ≠ 0 then p else [1])))
def cuttingTree {ι : Type*} : {n : ℕ} → (Fin n → Coefficients ι) → SignTree ι (Coefficients ι)
  | 0, _ => .leaf [1]
  | _ + 1, p => (chooseFactor (p 0)).bind fun first =>
    (cuttingTree fun i => p i.succ).bind fun rest => .leaf (mul first rest)
def rawTestTree {ι : Type*} {n : ℕ} (p : Fin n → Coefficients ι) : SignTree ι (Coefficients ι) :=
  (cuttingTree p).bind fun cutting =>
    let d := ParametricPolynomials.derivative cutting
    (leading d).bind (fun o => o.elim (SignTree.leaf cutting) (fun _ => SignTree.leaf (mul cutting d)))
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
  (leading q).bind
    (fun o => o.elim (SignTree.leaf 0) (fun pair => (matrixTree q g pair.1).bind compileSignature))
def powExpr {ι : Type*} (a : Expr ι) : ℕ → Expr ι
  | 0 => 1
  | n + 1 => a * powExpr a n
def endSignTree {ι : Type*} (p : Coefficients ι) (right : Bool) : SignTree ι SignType :=
  (leading p).bind (fun o => o.elim (SignTree.leaf 0)
    (fun z => (z.2 * powExpr (if right then 1 else -1) z.1).signTree))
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

/- Original statement definitions: MAISRealQuantifierElimination -/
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

/- Original statement definitions: QETools -/
section
noncomputable section
open Set MeasureTheory SignType
open scoped Classical RealInnerProductSpace
open MAIS.PolynomialBranches MAIS.RealQuantifierElimination
open MvPolynomial
namespace Dictionary.QE
variable {A I J : Type} {m n : ℕ}
abbrev P (I : Type) := MvPolynomial I ℚ
def eqP (u v : P I) : Formula I := .atom (u-v) 0
def ltP (u v : P I) : Formula I := .atom (v-u) 1
def leP (u v : P I) : Formula I := .not (ltP v u)
def impP (f g : Formula I) : Formula I := .not (.and f (.not g))
/-- Same finite-tuple binder as MAISO4Binder, without importing the O4 model. -/
def existsVec [Fintype A] (f : Formula (A ⊕ I)) : Formula I :=
  Formula.existsFin (f.rename (Sum.map (Fintype.equivFin A) id))
def everyVec [Fintype A] (f : Formula (A ⊕ I)) : Formula I := .not (existsVec (.not f))
def up (u : P I) : P (A ⊕ I) := rename Sum.inr u
def bound (a : A) : P (A ⊕ I) := X (.inl a)
abbrev R (n : ℕ) := EuclideanSpace ℝ (Fin n)
def dotP (u v : Fin n → P I) := ∑ k, u k*v k
end Dictionary.QE
end

/- Original statement definitions: QEName -/
section
noncomputable section
open Set MeasureTheory SignType
open scoped Classical RealInnerProductSpace
open MAIS.PolynomialBranches MAIS.RealQuantifierElimination
open MvPolynomial
namespace Dictionary.QE
variable {A I J : Type} {m n : ℕ}
open Filter Topology
/-- A rational polynomial together with two rational endpoints specifying an isolated real number. -/
structure Name where
  poly : Polynomial ℚ
  lo : ℚ
  hi : ℚ
/-- The characteristic-zero certificate shared by the rational evaluations on reals. -/
theorem realCharZeroCanonical : CharZero ℝ :=
  @FloorSemiring.instCharZero ℝ
    (@Ring.toSemiring ℝ (@DivisionRing.toRing ℝ Real.instDivisionRing)) Real.partialOrder
    (@FloorRing.toFloorSemiring ℝ Real.instRing Real.linearOrder Real.instFloorRing)

/-- The standard rational algebra on the real numbers. -/
noncomputable def realRatAlgebraCanonical : Algebra ℚ ℝ :=
  @DivisionRing.toRatAlgebra ℝ Real.instDivisionRing realCharZeroCanonical

/-- The tested number is a root strictly inside the nominated interval. -/
def Name.hit (c : Name) (r : ℝ) :=
  @Polynomial.aeval ℚ ℝ Rat.commSemiring Real.semiring realRatAlgebraCanonical r c.poly = 0 ∧ (c.lo:ℝ) < r ∧ r < c.hi
/-- The interval and nonzero rational polynomial name precisely the tested real number. -/
def Name.Names (c : Name) (r : ℝ) :=
  c.poly ≠ 0 ∧ ∀ s, c.hit s ↔ s = r
def Name.test (c : Name) (r : P I) : Formula I :=
  .and (eqP (Polynomial.aeval r c.poly) 0)
    (.and (ltP (C c.lo) r) (ltP r (C c.hi)))
def ratVal (p : P Empty) : ℚ := aeval (fun e : Empty => e.elim) p
def ratRun : SignTree Empty Bool → Bool
  | .leaf b => b
  | .test p f => ratRun (f (sign (ratVal p)))
/-- Bind all explicitly represented input reals. Only rational signs remain. -/
def decideNamed [Fintype I] (c : I → Name) (f : Formula I) : Bool :=
  ratRun (existsVec (I := Empty)
    (.and (.allFinite fun i => (c i).test (bound i)) (f.rename Sum.inl))).eliminate
end Dictionary.QE
end

/- Original statement definitions: QEIsolate -/
section
noncomputable section
open Set MeasureTheory SignType
open scoped Classical RealInnerProductSpace
open MAIS.PolynomialBranches MAIS.RealQuantifierElimination
open MvPolynomial
namespace Dictionary.QE
variable {A I J : Type} {m n : ℕ}
open Filter Topology
/-- One indeterminate remains after the data have been bound. -/
def uni (p : P Unit) : Polynomial ℚ := aeval (fun _ : Unit => (Polynomial.X : Polynomial ℚ)) p
def allPolys : SignTree Unit Bool → Finset (Polynomial ℚ)
  | .leaf _ => ∅
  | .test p f => insert (uni p) (Finset.univ.biUnion fun s => allPolys (f s))
def candidateRoots (t : SignTree Unit Bool) : Finset ℝ :=
  (allPolys t).biUnion fun p => (@Polynomial.aroots ℚ Rat.commRing p ℝ Real.commRing Real.instIsDomain realRatAlgebraCanonical).toFinset
def roots (t : SignTree Unit Bool) :=
  (candidateRoots t).filter fun y => t.run (fun _ => y) = true
/-- Finite rational-sign test for an output isolating interval. -/
def accepts (t : SignTree Unit Bool) (c : Name) : Bool :=
  let p := c.test (X () : P Unit)
  let q := Formula.ofSignTree t
  let e := Formula.and (impP p q) (impP q p)
  decide (c.poly ≠ 0) && ratRun
    (everyVec (I:=Empty) (e.rename Sum.inl)).eliminate
end Dictionary.QE
end

/- Original statement definitions: QEGraph -/
section
noncomputable section
open Set MeasureTheory SignType
open scoped Classical RealInnerProductSpace
open MAIS.PolynomialBranches MAIS.RealQuantifierElimination
open MvPolynomial
namespace Dictionary.QE
variable {A I J : Type} {m n : ℕ}
abbrev Vec (I : Type) (n : ℕ) := Fin n → P I
abbrev MatrixP (I : Type) (n m : ℕ) := Fin m → Vec I n
def raised (B : MatrixP I n m) : MatrixP (J ⊕ I) n m := fun j k => up (B j k)
def residualP (y : Vec I n) (B : MatrixP I n m) (z : Vec I m) : Vec I n :=
  fun k => y k - ∑ j, z j * B j k
def statP (lam : P I) (y : Vec I n) (B : MatrixP I n m) (z : Vec I m) : Formula I :=
  .and (.allFinite fun j => leP 0 (z j))
    (.and (.allFinite fun j => leP (dotP (residualP y B z) (B j)) lam)
      (.allFinite fun j => eqP (z j * (lam - dotP (residualP y B z) (B j))) 0))
def valueP (lam : P I) (y : Vec I n) (B : MatrixP I n m) (z : Vec I m) : P I :=
  dotP (residualP y B z) (residualP y B z) * C (1/2) + lam * ∑ j, z j
variable [Fintype A]
def graphP (lam : P I) (y : A → Vec I n) (p : A → P I) (B : MatrixP I n m)
    (r : P I) : Formula I :=
  .and (.allFinite fun j => eqP (dotP (B j) (B j)) 1)
    (existsVec (A := A × Fin m)
      (.and (.allFinite fun i => statP (up lam) (fun k => up (y i k)) (raised B)
          (fun j => bound (i,j)))
        (eqP (up r) (∑ i, up (p i) * valueP (up lam) (fun k => up (y i k))
          (raised B) (fun j => bound (i,j))))))
end Dictionary.QE
end

/- Original statement definitions: QELowest -/
section
noncomputable section
open Set MeasureTheory SignType
open scoped Classical RealInnerProductSpace
open MAIS.PolynomialBranches MAIS.RealQuantifierElimination
open MvPolynomial
namespace Dictionary.QE
variable {A I J : Type} {m n : ℕ}
abbrev MatrixSlot (n m : ℕ) := Option (Fin m × Fin n)
def matrixSlot : MatrixP (MatrixSlot n m ⊕ I) n m := fun j k => bound (some (j,k))
variable [Fintype A]
def lowestP (lam : P I) (y : A → Vec I n) (p : A → P I) (B : MatrixP I n m)
    (r : P I) : Formula I :=
  .and (graphP lam y p B r)
    (everyVec (A := MatrixSlot n m)
      (impP (graphP (up lam) (fun i k => up (y i k)) (fun i => up (p i))
         matrixSlot (bound none)) (leP (up r) (bound none))))
def minimumP (m : ℕ) (lam : P I) (y : A → Vec I n) (p : A → P I) (r : P I) : Formula I :=
  existsVec (A := MatrixSlot n m)
    (lowestP (up lam) (fun i k => up (y i k)) (fun i => up (p i)) matrixSlot (up r))
def matchP (V B : MatrixP I n m) (ε : P I) : Formula I :=
  .anyFinite fun τ : Equiv.Perm (Fin m) =>
    .allFinite fun j => leP (1-ε) (dotP (B (τ j)) (V j))
end Dictionary.QE
end

/- Original statement definitions: QEMerge -/
section
noncomputable section
open Set MeasureTheory SignType
open scoped Classical RealInnerProductSpace
open MAIS.PolynomialBranches MAIS.RealQuantifierElimination
open MvPolynomial
namespace Dictionary.QE
variable {A I J : Type} {m n : ℕ}
def residual2P (u v w : Vec I n) (a b : P I) : Vec I n :=
  fun k => u k - (a*v k + b*w k)
def nearP (u v w : Vec I n) (ε δ : P I) : Formula I :=
  let r : Vec (Bool ⊕ I) n := residual2P (fun k => up (u k)) (fun k => up (v k))
    (fun k => up (w k)) (bound false) (bound true)
  existsVec (A := Bool) (.and (leP (up δ) (bound false))
    (.and (leP (up δ) (bound true)) (.and (leP 0 (up ε)) (leP (dotP r r) ((up ε)^2)))))
def liveP (lam : P I) (y : Vec I n) (B : MatrixP I n m) (j : Fin m) : Formula I :=
  existsVec (A := Fin m)
    (.and (statP (up lam) (fun k => up (y k)) (raised B) bound) (ltP 0 (bound j)))
variable [Fintype A]
def mixP (lam : P I) (y : A → Vec I n) (p : A → P I) (V B : MatrixP I n m)
    (ε δ : P I) : Formula I :=
  .anyFinite fun j =>
    .and (.anyFinite fun k => .and (ltP 0 (p k)) (liveP lam (y k) B j))
      (.anyFinite fun i => .anyFinite fun l => .and (.constant (decide (i < l)))
        (.and (nearP (B j) (V i) (V l) ε δ)
          (.and (leP (dotP (B j) (V i)) (1-δ)) (leP (dotP (B j) (V l)) (1-δ)))))
end Dictionary.QE
end

/- Original statement definitions: QETests -/
section
noncomputable section
open Set MeasureTheory SignType
open scoped Classical RealInnerProductSpace
open MAIS.PolynomialBranches MAIS.RealQuantifierElimination
open MvPolynomial
namespace Dictionary.QE
variable {A I J : Type} {m n : ℕ}
variable [Fintype A]
/-- The encoded universal statement that every population optimizer recovers the target dictionary. -/
def recoverP (lam : P I) (y : A → Vec I n) (p : A → P I) (V : MatrixP I n m)
    (ε : P I) : Formula I :=
  everyVec (A := MatrixSlot n m)
    (impP (lowestP (up lam) (fun i k => up (y i k)) (fun i => up (p i))
      matrixSlot (bound none)) (matchP (raised V) matrixSlot (up ε)))
/-- The encoded universal statement that every population optimizer has a live merge. -/
def mergeP (lam : P I) (y : A → Vec I n) (p : A → P I) (V : MatrixP I n m)
    (ε δ : P I) : Formula I :=
  everyVec (A := MatrixSlot n m)
    (impP (lowestP (up lam) (fun i k => up (y i k)) (fun i => up (p i)) matrixSlot (bound none))
      (mixP (up lam) (fun i k => up (y i k)) (fun i => up (p i)) (raised V)
        matrixSlot (up ε) (up δ)))
/-- Free coordinates for the observations, singleton masses of the finite
nonnegative measure, reference dictionary, coding penalty and both tolerances. -/
abbrev Input (A : Type) (n m : ℕ) := A × Fin n ⊕ A ⊕ Fin m × Fin n ⊕ Fin 3
abbrev vars : A → Vec (Input A n m) n := fun i k => X (.inl (i,k))
abbrev probs : A → P (Input A n m) := fun i => X (.inr (.inl i))
abbrev features : MatrixP (Input A n m) n m := fun j k => X (.inr (.inr (.inl (j,k))))
abbrev param (i : Fin 3) : P (Input A n m) := X (.inr (.inr (.inr i)))
/-- Recovery formula with observations, masses, reference features, penalty and tolerances as inputs. -/
def allRecover (A : Type) [Fintype A] (n m : ℕ) : Formula (Input A n m) :=
  recoverP (param 0) vars probs features (param 1)
/-- Live-merge formula with observations, masses, reference features, penalty and tolerances as inputs. -/
def allMerge (A : Type) [Fintype A] (n m : ℕ) : Formula (Input A n m) :=
  mergeP (param 0) vars probs features (param 1) (param 2)
/-- The formula declaring the distinguished real coordinate to be the attained minimum cost. -/
def attained (A : Type) [Fintype A] (n m : ℕ) : Formula (Unit ⊕ Input A n m) :=
  minimumP m (up (param 0)) (fun i k => up (vars i k)) (fun i => up (probs i)) (bound ())
variable [MeasurableSpace A] [MeasurableSingletonClass A] (Y : A → R n) (ν : Measure A)
   [IsFiniteMeasure ν] (V : Dict (R n) m) {lam : ℝ} (ε δ : ℝ)
/-- Pack the finite data, raw singleton masses, reference columns and scalars.
All six theorems assume a strictly positive penalty. The three region tests
allow real inputs. The last three theorems require a valid algebraic name
for every coordinate, including the penalty and both real tolerances. -/
def pack (lam ε δ : ℝ) : Input A n m → ℝ :=
  Sum.elim (fun a => Y a.1 a.2)
    (Sum.elim (fun i => ν.real {i}) (Sum.elim (fun a => (V a.1 : R n) a.2) ![lam,ε,δ]))
end Dictionary.QE
end

/- Original statement definitions: QEFinish -/
section
noncomputable section
open Set MeasureTheory SignType
open scoped Classical RealInnerProductSpace
open MAIS.PolynomialBranches MAIS.RealQuantifierElimination
open MvPolynomial
namespace Dictionary.QE
variable {A I J : Type} {m n : ℕ}
/-- Eliminate the input names while keeping the cost as the sole free coordinate. -/
def bindData [Fintype I] (c : I → Name) (f : Formula (Unit ⊕ I)) : SignTree Unit Bool :=
  (existsVec (.and (.allFinite fun i => (c i).test (bound i))
    (f.rename Sum.swap))).eliminate
end Dictionary.QE
end

/- Original statement definitions: QEOutput -/
section
noncomputable section
open Set MeasureTheory SignType
open scoped Classical RealInnerProductSpace
open MAIS.PolynomialBranches MAIS.RealQuantifierElimination
open MvPolynomial
namespace Dictionary.QE
variable {A I J : Type} {m n : ℕ}
/-- Enumerate rational-polynomial and rational-endpoint triples, allowing
    repetition. Only sign-tree tests, not a real root oracle, accept an output. -/
def fromList (a : List ℚ) : Polynomial ℚ :=
  ∑ i ∈ Finset.range a.length, Polynomial.monomial i (a[i]?.getD 0)
def enumerate (j : ℕ) : Name :=
  let e := (Encodable.decode j : Option (List ℚ × ℚ × ℚ)).getD ([],0,0)
  ⟨fromList e.1,e.2.1,e.2.2⟩
/-- A successful rational name exists in the enumerated sequence. -/
def found (t : SignTree Unit Bool) := ∃ j : ℕ, accepts t (enumerate j) = true
/-- The first accepted name in the fixed enumeration, given proof that one is found. -/
def output (t : SignTree Unit Bool) (h : found t) : Name :=
  enumerate (Nat.find h)
end Dictionary.QE
end
namespace Dictionary.QE
open MvPolynomial
open MAIS.PolynomialBranches MAIS.RealQuantifierElimination
section
variable {A I J : Type} {m n : ℕ}
variable [Fintype A]
variable [MeasurableSpace A] [MeasurableSingletonClass A] (Y : A → R n) (ν : Measure A)
   [IsFiniteMeasure ν] (V : Dict (R n) m) {lam : ℝ} (ε δ : ℝ)
theorem recovery_region (hl : 0 < lam) :
    (allRecover A n m).eliminate.run (pack Y ν V lam ε δ) = true ↔
      ∀ U, Optimal lam (ν.map Y) U → Recovers V U ε := by sorry
theorem merge_region (hl : 0 < lam) :
    (allMerge A n m).eliminate.run (pack Y ν V lam ε δ) = true ↔
      ∀ U, Optimal lam (ν.map Y) U → LiveMerge lam (ν.map Y) V U ε δ := by sorry
theorem attained_region (hl : 0 < lam) (r : ℝ) :
    (attained A n m).eliminate.run (Sum.elim (fun _ => r) (pack Y ν V lam ε δ)) = true ↔
      ∃ U : Dict (R n) m, Optimal lam (ν.map Y) U ∧ r = objective lam (ν.map Y) U := by sorry
end
section
variable {A I J : Type} {m n : ℕ}
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] (Y : A → R n)
   (ν : Measure A) [IsFiniteMeasure ν] (V : Dict (R n) m) {lam : ℝ} (ε δ : ℝ)
theorem finite_decisions (hl : 0 < lam) (c : Input A n m → Name)
    (hc : ∀ i, (c i).Names (pack Y ν V lam ε δ i)) :
    (decideNamed c (allRecover A n m) = true ↔ ∀ U, Optimal lam (ν.map Y) U →
      Recovers V U ε) ∧
    (decideNamed c (allMerge A n m) = true ↔ ∀ U, Optimal lam (ν.map Y) U →
      LiveMerge lam (ν.map Y) V U ε δ) := by sorry
theorem algebraic_minimum (hl : 0 < lam) (c : Input A n m → Name)
    (hc : ∀ i, (c i).Names (pack Y ν V lam ε δ i)) :
    let t := bindData c (attained A n m)
    ∃ U : Dict (R n) m, Optimal lam (ν.map Y) U ∧
      roots t = {objective lam (ν.map Y) U} ∧
      IsAlgebraic ℚ (objective lam (ν.map Y) U) ∧
      (∃ d : Name, accepts t d = true) ∧
      (∀ d : Name, accepts t d = true ↔ d.Names (objective lam (ν.map Y) U)) := by sorry
end
section
variable {A I J : Type} {m n : ℕ}
theorem exact_output [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (Y : A → R n) (ν : Measure A) [IsFiniteMeasure ν] (V : Dict (R n) m)
    {lam : ℝ} (ε δ : ℝ) (hl : 0 < lam) (c : Input A n m → Name)
    (hc : ∀ i, (c i).Names (pack Y ν V lam ε δ i)) :
    let t := bindData c (attained A n m)
    ∃ h : found t, ∀ U : Dict (R n) m, Optimal lam (ν.map Y) U →
      (output t h).Names (objective lam (ν.map Y) U) := by sorry
end
end Dictionary.QE
