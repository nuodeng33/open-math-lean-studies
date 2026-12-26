module

public import MAISO45ClippedArea
public import MAISPolynomialBranches
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-! # Rational symbolic primitives for vertical strips -/

open MAIS.PolynomialBranches MvPolynomial
open scoped Interval

namespace MAIS.O45StripArithmetic

noncomputable section

def rational {ι : Type*} (r : ℚ) : Expr ι := .polynomial (C r)

@[simp] private theorem eval_rational {ι : Type*} (x : ι → ℝ) (r : ℚ) :
    (rational r).eval x = r := by
  simp [rational, Expr.eval]

def power {ι : Type*} (v : Expr ι) : ℕ → Expr ι
  | 0 => 1
  | n + 1 => power v n * v

@[simp] private theorem eval_power {ι : Type*} (x : ι → ℝ) (v : Expr ι) (n : ℕ) :
    (power v n).eval x = v.eval x ^ n := by
  induction n with
  | zero => simp [power]
  | succ n ih => simp [power, ih, pow_succ]

def sumList {ι : Type*} (terms : List (Expr ι)) : Expr ι :=
  terms.foldr (· + ·) 0

@[simp] theorem eval_sumList {ι : Type*} (x : ι → ℝ) (terms : List (Expr ι)) :
    (sumList terms).eval x = (terms.map (Expr.eval x)).sum := by
  induction terms with
  | nil => simp [sumList]
  | cons t ts ih => simpa [sumList] using congrArg (t.eval x + ·) ih

/-- Integrate a monomial over a signed interval. -/
def powerIntegral {ι : Type*} (i : ℕ) (left right : Expr ι) : Expr ι :=
  (power right (i+1) - power left (i+1)) / rational (i+1)

@[simp] theorem eval_powerIntegral {ι : Type*} (x : ι → ℝ) (i : ℕ) (left right : Expr ι) :
    (powerIntegral i left right).eval x = ∫ t in left.eval x..right.eval x, t ^ i := by
  rw [integral_pow]
  simp [powerIntegral]

/-- Integrate `x^i (a x + b)^n` by the binomial theorem. -/
def affinePowerIntegral {ι : Type*} (i n : ℕ) (a b left right : Expr ι) : Expr ι :=
  sumList (List.ofFn fun k : Fin (n + 1) =>
    rational (Nat.choose n k) * power a k * power b (n - k) * powerIntegral (i+k) left right)

theorem eval_affinePowerIntegral {ι : Type*} (x : ι → ℝ) (i n : ℕ)
    (a b left right : Expr ι) :
    (affinePowerIntegral i n a b left right).eval x =
      ∫ t in left.eval x..right.eval x, t ^ i * (a.eval x * t + b.eval x) ^ n := by
  simp only [affinePowerIntegral, eval_sumList, List.map_ofFn, List.sum_ofFn, Function.comp_apply, Expr.eval_mul,
    eval_rational, eval_power, eval_powerIntegral, Rat.cast_natCast]
  simp_rw [add_pow, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
      (n.choose k : ℝ) * a.eval x ^ k * b.eval x ^ (n-k) *
        (∫ t in left.eval x..right.eval x, t ^ (i+k)))]
    apply Finset.sum_congr rfl
    intro k hk
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [mul_pow, pow_add]
    ring
  · intro k hk
    exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- The contribution of one bivariate monomial between affine lower and
upper bounds. Reversing either pair of bounds gives signed integration. -/
def stripMonomial {ι : Type*} (i j : ℕ) (lower upper : Expr ι × Expr ι)
    (left right : Expr ι) : Expr ι :=
  (affinePowerIntegral i (j+1) upper.1 upper.2 left right -
    affinePowerIntegral i (j+1) lower.1 lower.2 left right) / rational (j+1)

theorem eval_stripMonomial {ι : Type*} (x : ι → ℝ) (i j : ℕ)
    (lower upper : Expr ι × Expr ι) (left right : Expr ι) :
    (stripMonomial i j lower upper left right).eval x =
      ∫ t in left.eval x..right.eval x,
        ∫ y in lower.1.eval x * t + lower.2.eval x..upper.1.eval x * t + upper.2.eval x,
          t ^ i * y ^ j := by
  simp only [stripMonomial, Expr.eval_div, Expr.eval_sub, eval_rational, Rat.cast_add, Rat.cast_one,
    Rat.cast_natCast, eval_affinePowerIntegral]
  simp_rw [intervalIntegral.integral_const_mul, integral_pow]
  rw [sub_div, ← intervalIntegral.integral_div, ← intervalIntegral.integral_div]
  rw [← intervalIntegral.integral_sub]
  · apply intervalIntegral.integral_congr
    intro t ht
    ring
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- A bivariate monomial with a coefficient specialized by sign branching. -/
structure Term (ι : Type*) where
  xDegree : ℕ
  yDegree : ℕ
  coefficient : Expr ι

def Term.polynomial {ι : Type*} (m : Term ι) (env : ι → ℝ) :
    MAIS.O45ClippedArea.PlanePolynomial :=
  Polynomial.monomial m.yDegree (Polynomial.monomial m.xDegree (m.coefficient.eval env))

/-- Interpret a list of symbolic terms as a bivariate real polynomial. -/
def polynomial {ι : Type*} (terms : List (Term ι)) (env : ι → ℝ) :
    MAIS.O45ClippedArea.PlanePolynomial :=
  (terms.map fun m => m.polynomial env).sum

@[simp] private theorem term_value {ι : Type*} (m : Term ι) (env : ι → ℝ) (x y : ℝ) :
    (m.polynomial env).value x y = m.coefficient.eval env * x ^ m.xDegree * y ^ m.yDegree := by
  simp [Term.polynomial, MAIS.O45ClippedArea.PlanePolynomial.value, Polynomial.eval_monomial]

/- Polynomial arithmetic on monomial lists keeps symbolic coefficients
as expressions while leaving their real interpretation in Mathlib. -/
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

@[simp] theorem polynomial_constant {ι : Type*} (env : ι → ℝ) (v : Expr ι) :
    polynomial (constant v) env = Polynomial.C (Polynomial.C (v.eval env)) := by
  simp [polynomial, constant, Term.polynomial, Polynomial.monomial_zero_left]

@[simp] theorem polynomial_first {ι : Type*} (env : ι → ℝ) :
    polynomial (first : List (Term ι)) env = Polynomial.C Polynomial.X := by
  simp [polynomial, first, Term.polynomial, Polynomial.monomial_zero_left, Polynomial.monomial_one_one_eq_X]

@[simp] theorem polynomial_second {ι : Type*} (env : ι → ℝ) :
    polynomial (second : List (Term ι)) env = Polynomial.X := by
  simp [polynomial, second, Term.polynomial, Polynomial.monomial_zero_left, Polynomial.monomial_one_one_eq_X]

@[simp] theorem polynomial_append {ι : Type*} (env : ι → ℝ) (p q : List (Term ι)) :
    polynomial (p ++ q) env = polynomial p env + polynomial q env := by
  simp [polynomial]

@[simp] theorem polynomial_neg {ι : Type*} (env : ι → ℝ) (p : List (Term ι)) :
    polynomial (neg p) env = -polynomial p env := by
  induction p with
  | nil => simp [neg, polynomial]
  | cons m p ih =>
    have he : ({m with coefficient := -m.coefficient} : Term ι).polynomial env = -m.polynomial env := by
      simp [Term.polynomial]
    change ({m with coefficient := -m.coefficient} : Term ι).polynomial env + polynomial (neg p) env =
      -(m.polynomial env + polynomial p env)
    rw [he, ih, neg_add]

@[simp] theorem polynomial_sub {ι : Type*} (env : ι → ℝ) (p q : List (Term ι)) :
    polynomial (sub p q) env = polynomial p env - polynomial q env := by
  simp [sub, sub_eq_add_neg]

private theorem polynomial_times {ι : Type*} (env : ι → ℝ) (m n : Term ι) :
    (times m n).polynomial env = m.polynomial env * n.polynomial env := by
  simp [times, Term.polynomial, Polynomial.monomial_mul_monomial]

@[simp] theorem polynomial_mul {ι : Type*} (env : ι → ℝ) (p q : List (Term ι)) :
    polynomial (mul p q) env = polynomial p env * polynomial q env := by
  have h (m : Term ι) : polynomial (q.map (times m)) env = m.polynomial env * polynomial q env := by
    induction q with
    | nil => simp [polynomial]
    | cons n q ih =>
      change (times m n).polynomial env + polynomial (q.map (times m)) env =
        m.polynomial env * (n.polynomial env + polynomial q env)
      rw [polynomial_times, ih, mul_add]
  induction p with
  | nil => simp [mul, polynomial]
  | cons m p ih =>
    simp only [mul, List.flatMap_cons, polynomial_append, h]
    rw [show p.flatMap (fun t => List.map (times t) q) = mul p q from rfl, ih]
    simp [polynomial, add_mul]

@[simp] theorem polynomial_square {ι : Type*} (env : ι → ℝ) (p : List (Term ι)) :
    polynomial (square p) env = polynomial p env ^ 2 := by
  simp [square, pow_two]

end Terms

def evaluatedLine {ι : Type*} (line : Expr ι × Expr ι) (env : ι → ℝ) : Polynomial ℝ :=
  Polynomial.C (line.1.eval env) * Polynomial.X + Polynomial.C (line.2.eval env)

private theorem eval_evaluatedLine {ι : Type*} (line : Expr ι × Expr ι) (env : ι → ℝ) (x : ℝ) :
    (evaluatedLine line env).eval x = line.1.eval env * x + line.2.eval env := by
  simp [evaluatedLine]

private theorem slice_integrable (p : MAIS.O45ClippedArea.PlanePolynomial) (L U : Polynomial ℝ)
    (a b : ℝ) :
    IntervalIntegrable (fun x => ∫ y in L.eval x..U.eval x, p.value x y) MeasureTheory.volume a b := by
  simp_rw [MAIS.O45ClippedArea.integral_polynomial_slice_eq]
  exact (Polynomial.continuous _).intervalIntegrable _ _

/-- Integrate a polynomial over a single strip with two affine bounds. -/
def integrateTerms {ι : Type*} (terms : List (Term ι)) (lower upper : Expr ι × Expr ι)
    (left right : Expr ι) : Expr ι :=
  sumList (terms.map fun m => m.coefficient * stripMonomial m.xDegree m.yDegree lower upper left right)

theorem eval_integrateTerms {ι : Type*} (env : ι → ℝ) (terms : List (Term ι))
    (lower upper : Expr ι × Expr ι) (left right : Expr ι) :
    (integrateTerms terms lower upper left right).eval env =
      ∫ x in left.eval env..right.eval env,
        ∫ y in (evaluatedLine lower env).eval x..(evaluatedLine upper env).eval x,
          (polynomial terms env).value x y := by
  induction terms with
  | nil =>
    simp [integrateTerms, polynomial, MAIS.O45ClippedArea.PlanePolynomial.value]
  | cons m terms ih =>
    have hterm :
        (m.coefficient * stripMonomial m.xDegree m.yDegree lower upper left right).eval env =
          ∫ x in left.eval env..right.eval env,
            ∫ y in (evaluatedLine lower env).eval x..(evaluatedLine upper env).eval x,
              (m.polynomial env).value x y := by
      rw [Expr.eval_mul, eval_stripMonomial, ← intervalIntegral.integral_const_mul]
      simp only [term_value, eval_evaluatedLine]
      apply intervalIntegral.integral_congr
      intro x hx
      dsimp only
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro y hy
      ring
    have hcons : (integrateTerms (m :: terms) lower upper left right).eval env =
        (m.coefficient * stripMonomial m.xDegree m.yDegree lower upper left right).eval env +
          (integrateTerms terms lower upper left right).eval env := by
      change ((sumList _) : Expr ι).eval env = _
      rfl
    rw [hcons, hterm, ih, ← intervalIntegral.integral_add (slice_integrable _ _ _ _ _)
      (slice_integrable _ _ _ _ _)]
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [← intervalIntegral.integral_add]
    · apply intervalIntegral.integral_congr
      intro y hy
      simp [polynomial, MAIS.O45ClippedArea.PlanePolynomial.value]
    · exact (Polynomial.continuous_eval₂ _ _).intervalIntegrable _ _
    · exact (Polynomial.continuous_eval₂ _ _).intervalIntegrable _ _

end

end MAIS.O45StripArithmetic

#print axioms MAIS.O45StripArithmetic.eval_stripMonomial

#print axioms MAIS.O45StripArithmetic.eval_integrateTerms
