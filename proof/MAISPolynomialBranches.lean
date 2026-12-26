module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Basic.Real.Basic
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

def run {ι α : Type*} (x : ι → ℝ) : SignTree ι α → α
  | .leaf a => a
  | .test p next => run x (next (sign (MvPolynomial.aeval x p)))

@[simp] theorem run_leaf {ι α : Type*} (x : ι → ℝ) (a : α) :
    run x (.leaf a) = a := rfl

@[simp] theorem run_test {ι α : Type*} (x : ι → ℝ) (p : MvPolynomial ι ℚ)
    (next : SignType → SignTree ι α) :
    run x (.test p next) = run x (next (sign (MvPolynomial.aeval x p))) := rfl

@[simp] theorem run_bind {ι α β : Type*} (x : ι → ℝ) (t : SignTree ι α)
    (f : α → SignTree ι β) : run x (t.bind f) = run x (f (run x t)) := by
  induction t with
  | leaf => rfl
  | test p next ih => exact ih (sign (MvPolynomial.aeval x p))

/-- Sequence a finite family of sign tests without fixing the parameters. -/
def sequenceFin {ι α : Type*} : {n : ℕ} → (Fin n → SignTree ι α) → SignTree ι (Fin n → α)
  | 0, _ => .leaf Fin.elim0
  | _ + 1, f => (f 0).bind fun a =>
    (sequenceFin fun i => f i.succ).bind fun tail => .leaf (Fin.cons a tail)

@[simp] theorem run_sequenceFin {ι α : Type*} {n : ℕ} (x : ι → ℝ) (f : Fin n → SignTree ι α) :
    (sequenceFin f).run x = fun i => (f i).run x := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    simp only [sequenceFin, run_bind, run_leaf, ih]
    exact funext (Fin.cases rfl (fun _ => rfl))

def sequenceFinite {ι α β : Type*} [Fintype α] (f : α → SignTree ι β) : SignTree ι (α → β) :=
  let e := Fintype.equivFin α
  (sequenceFin fun j => f (e.symm j)).bind fun values => .leaf fun i => values (e i)

@[simp] theorem run_sequenceFinite {ι α β : Type*} [Fintype α] (x : ι → ℝ)
    (f : α → SignTree ι β) : (sequenceFinite f).run x = fun i => (f i).run x := by
  simp [sequenceFinite]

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

@[simp] theorem eval_zero {ι : Type*} (x : ι → ℝ) :
    eval x (0 : Expr ι) = 0 := map_zero (MvPolynomial.aeval x)

@[simp] theorem eval_one {ι : Type*} (x : ι → ℝ) :
    eval x (1 : Expr ι) = 1 := map_one (MvPolynomial.aeval x)

@[simp] theorem eval_add {ι : Type*} (x : ι → ℝ) (a b : Expr ι) :
    eval x (a + b) = eval x a + eval x b := rfl

@[simp] theorem eval_neg {ι : Type*} (x : ι → ℝ) (a : Expr ι) :
    eval x (-a) = -eval x a := rfl

@[simp] theorem eval_mul {ι : Type*} (x : ι → ℝ) (a b : Expr ι) :
    eval x (a * b) = eval x a * eval x b := rfl

@[simp] theorem eval_sub {ι : Type*} (x : ι → ℝ) (a b : Expr ι) :
    eval x (a - b) = eval x a - eval x b := by
  rw [sub_eq_add_neg]
  rfl

@[simp] theorem eval_div {ι : Type*} (x : ι → ℝ) (a b : Expr ι) :
    eval x (a / b) = eval x a / eval x b := by
  rw [div_eq_mul_inv]
  rfl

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

private theorem fractionTree_correct {ι : Type*} (x : ι → ℝ) (a : Expr ι) :
    let f := (fractionTree a).run x
    MvPolynomial.aeval x f.den ≠ 0 ∧ MvPolynomial.aeval x f.num / MvPolynomial.aeval x f.den = a.eval x := by
  induction a with
  | polynomial p => simp [fractionTree, eval]
  | add a b ha hb =>
    simp only [fractionTree, SignTree.run_bind, SignTree.run_leaf, map_mul, map_add, eval]
    refine ⟨mul_ne_zero ha.1 hb.1, ?_⟩
    rw [← ha.2, ← hb.2]
    field_simp [ha.1, hb.1]
  | neg a ha =>
    simp only [fractionTree, SignTree.run_bind, SignTree.run_leaf, map_neg, eval]
    exact ⟨ha.1, by rw [neg_div, ha.2]⟩
  | mul a b ha hb =>
    simp only [fractionTree, SignTree.run_bind, SignTree.run_leaf, map_mul, eval]
    exact ⟨mul_ne_zero ha.1 hb.1, by rw [mul_div_mul_comm, ha.2, hb.2]⟩
  | inv a ha =>
    simp only [fractionTree, SignTree.run_bind, SignTree.run_test, eval]
    split_ifs with h
    · have hn := sign_eq_zero_iff.mp h
      have hz : a.eval x = 0 := by rw [← ha.2, hn, zero_div]
      simp [hz]
    · have hn : MvPolynomial.aeval x ((fractionTree a).run x).num ≠ 0 :=
        mt sign_eq_zero_iff.mpr h
      refine ⟨hn, ?_⟩
      simp only [SignTree.run_leaf]
      rw [← ha.2, inv_div]

/-- Compile a sign of an arithmetic expression into parameter polynomial tests. -/
def signTree {ι : Type*} (a : Expr ι) : SignTree ι SignType :=
  (fractionTree a).bind fun f => .test (f.num * f.den) .leaf

@[simp] theorem run_signTree {ι : Type*} (x : ι → ℝ) (a : Expr ι) :
    (a.signTree.run x) = sign (a.eval x) := by
  let f := (fractionTree a).run x
  have h := fractionTree_correct x a
  let n : ℝ := MvPolynomial.aeval x f.num
  let d : ℝ := MvPolynomial.aeval x f.den
  have hd : d ≠ 0 := h.1
  have hval : n / d = a.eval x := h.2
  simp only [signTree, SignTree.run_bind, SignTree.run_test, SignTree.run_leaf, map_mul]
  change sign (n * d) = sign (a.eval x)
  rw [← hval]
  have he : n * d = (n / d) * (d * d) := by field_simp
  rw [he, sign_mul, sign_pos (mul_self_pos.mpr hd), mul_one]

end Expr

#print axioms MAIS.PolynomialBranches.Expr.run_signTree

end

end MAIS.PolynomialBranches
