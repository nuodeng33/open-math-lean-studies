module

public import SignBudget.Model
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Polynomial.Sturm

@[expose] public section

set_option autoImplicit false
open MvPolynomial
noncomputable section
namespace SignBudget.Pencil

abbrev Grid (d r : ℕ) := Fin r → Fin d
abbrev Form (r : ℕ) := MvPolynomial (Fin r) ℝ

def seedBase (d : ℕ) : ℕ := 4*d + 1

def leading (d : ℕ) {r : ℕ} (i : Fin r) : ℝ :=
  (d+1 : ℝ) * (seedBase d : ℝ)^i.val

def penalty (d r : ℕ) : Form r :=
  ∑ i : Fin r, C ((seedBase d : ℝ)^i.val) *
    (X i ^ (d+1) - C (d+1 : ℝ) * X i + C (d+1 : ℝ))

def objective (d : ℕ) {r : ℕ} (F : Form r) (s : ℝ) : Form r :=
  penalty d r + C s * F

def rhs (d : ℕ) {r : ℕ} (F : Form r) (s : ℝ) (i : Fin r) : Form r :=
  1 - C (s / leading d i) * pderiv i F

def stationary (d : ℕ) {r : ℕ} (F : Form r) (s : ℝ) (z : Fin r → ℝ) : Prop :=
  ∀ i, z i ^ d = eval z (rhs d F s i)

def infVal {r : ℕ} (F : Form r) := sInf (Set.range fun z => eval z F)

end SignBudget.Pencil
