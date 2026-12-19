module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Sign.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite polynomial-sign branching

The tests in a compiled tree are rational-coefficient polynomials in
the parameters. Arithmetic expressions use total division. Compilation
branches on zero before inverting a fraction, so the denominator at
every reached leaf is nonzero.
-/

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

def eval {ι : Type*} (x : ι → ℝ) : Expr ι → ℝ
  | .polynomial p => MvPolynomial.aeval x p
  | .add a b => eval x a + eval x b
  | .neg a => -eval x a
  | .mul a b => eval x a * eval x b
  | .inv a => (eval x a)⁻¹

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

theorem fractionTree_polynomial {ι : Type*} (p : MvPolynomial ι ℚ) :
    fractionTree (.polynomial p) = .leaf ⟨p, 1⟩ := rfl

theorem fractionTree_add {ι : Type*} (a b : Expr ι) :
    fractionTree (.add a b) = ((fractionTree a).bind fun f => (fractionTree b).bind fun g =>
      .leaf ⟨f.num * g.den + g.num * f.den, f.den * g.den⟩) := rfl

theorem fractionTree_neg {ι : Type*} (a : Expr ι) :
    fractionTree (.neg a) = ((fractionTree a).bind fun f => .leaf ⟨-f.num, f.den⟩) := rfl

theorem fractionTree_mul {ι : Type*} (a b : Expr ι) :
    fractionTree (.mul a b) = ((fractionTree a).bind fun f => (fractionTree b).bind fun g =>
      .leaf ⟨f.num * g.num, f.den * g.den⟩) := rfl

theorem fractionTree_inv {ι : Type*} (a : Expr ι) :
    fractionTree (.inv a) = ((fractionTree a).bind fun f =>
      .test f.num fun s => if s = 0 then .leaf ⟨0, 1⟩ else .leaf ⟨f.den, f.num⟩) := rfl

/-- Compile a sign of an arithmetic expression into parameter polynomial tests. -/
def signTree {ι : Type*} (a : Expr ι) : SignTree ι SignType :=
  (fractionTree a).bind fun f => .test (f.num * f.den) .leaf

end Expr

end

end MAIS.PolynomialBranches
