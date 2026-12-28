module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-!
# Typical costs, midpoint inequalities and quartic competition

Chapter 6 of Structural Competition in Computation, second edition.
The topology of each degree stratum is relative to its nonzero leading
coefficient. The typical cost endpoints distinguish polynomial identities
from real density. At budgets seven and eight we have universal exact
coverage at degrees 42 and 55. At degrees 32, 44 and 56 the results below
cover both unbounded tails on every cubic line. They leave the middle
interval and hence the proposed global thresholds open. The midpoint
tests relate these thresholds to three exact-degree gap predicates.
At degree 56, closure precedes taking slices and distances. Both
sets of polynomial programs are specified explicitly.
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

def outputs (m r : ℕ) : Set (Fin (r+1) → ℝ) :=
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

namespace MultiplicationBudget.Spectra
open Polynomial

def Universal (m r : ℕ) : Prop :=
  ∀ p : ℝ[X], p.natDegree = r → Computes (inputs ℝ) m p

end MultiplicationBudget.Spectra

namespace Ch6Upper.Seven42
open MultiplicationBudget

/-- Every real degree-42 polynomial is exactly computable with 7 products. -/
theorem universal_seven_42 : Spectra.Universal 7 42 := by sorry

end Ch6Upper.Seven42

namespace Ch6Upper.Eight55
open MultiplicationBudget

/-- Every real degree-55 polynomial is exactly computable with 8 products. -/
theorem universal_eight_55 : Spectra.Universal 8 55 := by sorry

end Ch6Upper.Eight55

namespace Ch6Upper.TypicalCost
open Set Polynomial MultiplicationBudget
open scoped Topology Classical

abbrev Vec (r : ℕ) := Fin (r + 1) → ℝ

variable {X : Type*} [TopologicalSpace X]

def stratum (c : X → ℕ) (j : ℕ) : Set X := {x | c x = j}
def available (c : X → ℕ) (m : ℕ) : Set X := {x | c x ≤ m}
def typical (c : X → ℕ) : Set ℕ := {j | (interior (stratum c j)).Nonempty}
def regular (c : X → ℕ) : Set X := ⋃ j : ℕ, interior (stratum c j)

abbrev Targets (r : ℕ) := {v : Vec r // v (Fin.last r) ≠ 0}
def E (m r : ℕ) : Set (Targets r) := {x | x.val ∈ RationalChart.outputs m r}
def H (m r : ℕ) : Set (Targets r) := (closure (E m r))ᶜ

/-- Horner evaluation gives an explicit bound for every target of positive degree. -/
theorem target_horner (r : ℕ) (hr : 0 < r) (x : Targets r) : x ∈ E (r - 1) r := by sorry

def cost (r : ℕ) (hr : 0 < r) (x : Targets r) : ℕ :=
  Nat.find (show ∃ m, x ∈ E m r from ⟨r - 1, target_horner r hr x⟩)

def T (r : ℕ) (hr : 0 < r) := typical (cost r hr)
def leastTypical (r : ℕ) (hr : 0 < r) : ℕ := sInf (T r hr)
def tau (r : ℕ) (hr : 0 < r) : ℕ := sSup (T r hr)

/-- The minimum attained cost is bounded by a budget precisely on its feasible set. -/
theorem cost_le_iff (r : ℕ) (hr : 0 < r) (x : Targets r) (m : ℕ) :
    cost r hr x ≤ m ↔ x ∈ E m r := by sorry

/-- The interiors of the relative cost strata cover a dense set. -/
theorem cost_regular_dense (r : ℕ) (hr : 0 < r) : Dense (regular (cost r hr)) := by sorry

/-- Both typical endpoints exist. The least detects absence of rational identities and the greatest detects real density. -/
theorem published_typical_endpoints (r : ℕ) (hr : 0 < r) :
    (T r hr).Finite ∧ (T r hr).Nonempty ∧
    ∃ a b : ℕ,
      IsLeast (T r hr) a ∧
      IsLeast {m : ℕ | (interior (E m r)).Nonempty} a ∧
      IsLeast {m : ℕ | AlgebraicBoundary.NoIdentity m r} a ∧
      IsGreatest (T r hr) b ∧
      IsLeast {m : ℕ | ¬ (H m r).Nonempty} b ∧
      IsLeast {m : ℕ | ∃ U : Set (Targets r), IsOpen U ∧ Dense U ∧ U ⊆ E m r} b := by sorry

/-- Relative density is equivalent to coefficient-space approximation after fixing the degree. -/
theorem dense_iff_ambient (m r : ℕ) :
    Dense (E m r) ↔ AlgebraicBoundary.DenseAt m r := by sorry

/-- The greatest typical cost is at most the budget exactly when every target of this degree is approximable. -/
theorem tau_le_iff_actual_dense (r : ℕ) (hr : 0 < r) (m : ℕ) :
    tau r hr ≤ m ↔ AlgebraicBoundary.DenseAt m r := by sorry

/-- Every budget has a positive maximum approximable degree. -/
theorem positive_dense_max (m : ℕ) : 0 < AlgebraicBoundary.d m := by sorry

end Ch6Upper.TypicalCost

namespace Ch6Upper.BoxInverse

abbrev VecN (n : ℕ) := Fin n → ℝ

end Ch6Upper.BoxInverse

namespace Ch6Upper.Dyadic224

abbrev VecN (n : ℕ) := Ch6Upper.BoxInverse.VecN n

end Ch6Upper.Dyadic224

namespace Book06.CubicLine
open Polynomial Ch6Upper.Dyadic224

noncomputable def cL {n : ℕ} (z : VecN n) (h0 : 0 < n) (h1 : 1 < n) : ℝ[X] :=
  X ^ 4 + C (z ⟨0, h0⟩) * X ^ 2 + C (z ⟨1, h1⟩) * X

noncomputable def cH {n : ℕ} (z : VecN n) (h7 : 7 < n) : ℝ[X] :=
  X ^ 8 +
    C (z ⟨2, lt_of_le_of_lt (by decide : 2 ≤ 7) h7⟩) * X ^ 6 + C (z ⟨3, lt_of_le_of_lt (by decide : 3 ≤ 7) h7⟩) * X ^ 5 +
    C (z ⟨4, lt_of_le_of_lt (by decide : 4 ≤ 7) h7⟩) * X ^ 4 + C (z ⟨5, lt_of_le_of_lt (by decide : 5 ≤ 7) h7⟩) * X ^ 3 +
    C (z ⟨6, lt_of_le_of_lt (by decide : 6 ≤ 7) h7⟩) * X ^ 2 + C (z ⟨7, h7⟩) * X

noncomputable def cT {n : ℕ} (z : VecN n) (h7 : 7 < n) : ℝ[X] :=
  cH z h7 * cL z (lt_of_le_of_lt (by decide : 0 ≤ 7) h7) (lt_of_le_of_lt (by decide : 1 ≤ 7) h7)

noncomputable def cM {n : ℕ} (z : VecN n) (h11 : 11 < n) : ℝ[X] :=
  cT z (lt_of_le_of_lt (by decide : 7 ≤ 11) h11) +
    C (z ⟨8, lt_of_le_of_lt (by decide : 8 ≤ 11) h11⟩) * cH z (lt_of_le_of_lt (by decide : 7 ≤ 11) h11) +
    C (z ⟨9, lt_of_le_of_lt (by decide : 9 ≤ 11) h11⟩) * X ^ 4 + C (z ⟨10, lt_of_le_of_lt (by decide : 10 ≤ 11) h11⟩) * X ^ 2 + C (z ⟨11, h11⟩) * X

noncomputable def cR {n : ℕ} (z : VecN n) (h14 : 14 < n) : ℝ[X] :=
  cH z (lt_of_le_of_lt (by decide : 7 ≤ 14) h14) +
    C (z ⟨12, lt_of_le_of_lt (by decide : 12 ≤ 14) h14⟩) * X ^ 4 + C (z ⟨13, lt_of_le_of_lt (by decide : 13 ≤ 14) h14⟩) * X ^ 2 + C (z ⟨14, h14⟩) * X

noncomputable def cN {n : ℕ} (z : VecN n) (h18 : 18 < n) : ℝ[X] :=
  C (z ⟨15, lt_of_le_of_lt (by decide : 15 ≤ 18) h18⟩) * cH z (lt_of_le_of_lt (by decide : 7 ≤ 18) h18) +
    C (z ⟨16, lt_of_le_of_lt (by decide : 16 ≤ 18) h18⟩) * X ^ 4 + C (z ⟨17, lt_of_le_of_lt (by decide : 17 ≤ 18) h18⟩) * X ^ 2 + C (z ⟨18, h18⟩) * X

noncomputable def cK {n : ℕ} (z : VecN n) (h22 : 22 < n) : ℝ[X] :=
  C (z ⟨19, lt_of_le_of_lt (by decide : 19 ≤ 22) h22⟩) * cH z (lt_of_le_of_lt (by decide : 7 ≤ 22) h22) +
    C (z ⟨20, lt_of_le_of_lt (by decide : 20 ≤ 22) h22⟩) * X ^ 4 + C (z ⟨21, lt_of_le_of_lt (by decide : 21 ≤ 22) h22⟩) * X ^ 2 + C (z ⟨22, h22⟩) * X

noncomputable def cA {n : ℕ} (z : VecN n) (h23 : 23 < n) : ℝ[X] :=
  cM z (lt_of_le_of_lt (by decide : 11 ≤ 23) h23) ^ 2 - cN z (lt_of_le_of_lt (by decide : 18 ≤ 23) h23) ^ 2 +
    C (z ⟨23, h23⟩) * (cR z (lt_of_le_of_lt (by decide : 14 ≤ 23) h23) ^ 2 - cK z (lt_of_le_of_lt (by decide : 22 ≤ 23) h23) ^ 2)

noncomputable def cB {n : ℕ} (z : VecN n) (h22 : 22 < n) : ℝ[X] :=
  cM z (lt_of_le_of_lt (by decide : 11 ≤ 22) h22) * cR z (lt_of_le_of_lt (by decide : 14 ≤ 22) h22) - cN z (lt_of_le_of_lt (by decide : 18 ≤ 22) h22) * cK z (h22)

/-! ### 2. The Three Charts `(6, 32, 31)`, `(7, 44, 43)`, `(8, 56, 55)` -/

noncomputable def cubic6Poly (z : VecN 31) : ℝ[X] :=
  let H := cH z (by decide)
  let T := cT z (by decide)
  let M := cM z (by decide)
  let R := cR z (by decide)
  let N := cN z (by decide)
  let P := (M + N) * (M - N)
  let F := P + C (z 20) * T + C (z 21) * H + C (z 22) * X ^ 4 + C (z 23) * X ^ 2 + C (z 24) * X
  let G := R + C (z 19)
  F * G + C (z 25) * T + C (z 26) * H + C (z 27) * X ^ 4 + C (z 28) * X ^ 2 + C (z 29) * X + C (z 30)

noncomputable def cubic6Map (z : VecN 31) : VecN 31 :=
  fun i => (cubic6Poly z - X ^ 3).coeff i.val

noncomputable def cubic7Poly (z : VecN 43) : ℝ[X] :=
  let H := cH z (by decide)
  let T := cT z (by decide)
  let A := cA z (by decide)
  let B := cB z (by decide)
  let F := A + C (z 24) * B + C (z 25) * T + C (z 26) * H + C (z 27) * X ^ 4 +
    C (z 28) * X ^ 2 + C (z 29) * X + C (z 30)
  let G := B + C (z 31) * T + C (z 32) * H + C (z 33) * X ^ 4 +
    C (z 34) * X ^ 2 + C (z 35) * X + C (z 36)
  F * G + C (z 37) * T + C (z 38) * H + C (z 39) * X ^ 4 +
    C (z 40) * X ^ 2 + C (z 41) * X + C (z 42)

noncomputable def cubic7Map (z : VecN 43) : VecN 43 :=
  fun i => (cubic7Poly z - X ^ 3).coeff i.val

noncomputable def cubic8Poly (z : VecN 55) : ℝ[X] :=
  let H := cH z (by decide)
  let T := cT z (by decide)
  let A := cA z (by decide)
  let B := cB z (by decide)
  let F0 := A + C (z 24) * X + C (z 25) * X ^ 2 + C (z 26) * X ^ 4 +
    C (z 27) * H + C (z 28) * T + C (z 29) * B
  let G0 := B + C (z 30) * X + C (z 31) * X ^ 2 + C (z 32) * X ^ 4 +
    C (z 33) * H + C (z 34) * T
  let Z := F0 * G0
  let P0 := Z + C (z 35) * X + C (z 36) * X ^ 2 + C (z 37) * X ^ 4 +
    C (z 38) * H + C (z 39) * T + C (z 40) * B + C (z 41) * A
  let Q0 := T + C (z 42) * X + C (z 43) * X ^ 2 + C (z 44) * X ^ 4 + C (z 45) * H
  P0 * Q0 + C (z 46) * X + C (z 47) * X ^ 2 + C (z 48) * X ^ 4 +
    C (z 49) * H + C (z 50) * T + C (z 51) * B + C (z 52) * A + C (z 53) * Z + C (z 54)

noncomputable def cubic8Map (z : VecN 55) : VecN 55 :=
  fun i => (cubic8Poly z - X ^ 3).coeff i.val

end Book06.CubicLine

namespace Book06.CubicLine.FreeRows
open Polynomial MultiplicationBudget Ch6Upper.Dyadic224

def TwoTails (r m : ℕ) (poly : VecN (r - 1) → ℝ[X])
    (F : VecN (r - 1) → VecN (r - 1)) (guard : VecN (r - 1) → Prop) : Prop :=
  ∀ P : ℝ[X], P.natDegree = r →
    ∃ M : ℝ, 0 < M ∧ ∃ a t : ℝ, a ≠ 0 ∧ ∃ (sLine : ℝ → ℝ) (zLine : ℝ → VecN (r - 1)),
    ∀ c : ℝ, M ≤ |c| →
      sLine c ≠ 0 ∧ AnalyticAt ℝ sLine c ∧ AnalyticAt ℝ zLine c ∧ guard (zLine c) ∧
      Function.Bijective (fderiv ℝ F (zLine c)) ∧
      C a * (C ((sLine c)^r) * (poly (zLine c)).comp (C (sLine c)⁻¹ * X)).comp (X+C (-t)) =
        P + C c * X ^ 3 ∧
      Computes (inputs ℝ) m (P + C c * X ^ 3)

/-- At degree 32, every cubic line admits regular analytic lifts for both sufficiently large signs with budget 6. -/
theorem cubic6_two_tails :
    TwoTails 32 6 cubic6Poly cubic6Map (fun _ => True) := by sorry

/-- At degree 44, every cubic line admits regular analytic lifts for both sufficiently large signs with budget 7. -/
theorem cubic7_two_tails :
    TwoTails 44 7 cubic7Poly cubic7Map (fun z => 3 < z 23) := by sorry

/-- At degree 56, every cubic line admits regular analytic lifts for both sufficiently large signs with budget 8. -/
theorem cubic8_two_tails :
    TwoTails 56 8 cubic8Poly cubic8Map (fun z => 1 / 8 < z 23) := by sorry

end Book06.CubicLine.FreeRows

/-! ## The two local midpoint inequalities in the actual model
No truth values are assigned to the three gap predicates. -/
namespace MF25.LocalConvexity
open Classical in
noncomputable def bit (P : Prop) : Nat := if P then 1 else 0
end MF25.LocalConvexity

namespace MF25.LocalConvexity.Circuits
open MultiplicationBudget MultiplicationBudget.AlgebraicBoundary

/-- The target space in degree r, with its subspace topology. -/
abbrev Targets (r : ℕ) := {v : Fin (r+1) → ℝ // v (Fin.last r) ≠ 0}

/-- Real programs at budget m, with no restriction on intermediate degrees. -/
def E (m r : ℕ) : Set (Targets r) :=
  {v | v.val ∈ RationalChart.outputs m r}

/-- The complement of the relative closure in the exact-degree locus. -/
def H (m r : ℕ) : Set (Targets r) := (closure (E m r))ᶜ

def Gap (m r : ℕ) : Prop := (H m r).Nonempty

theorem actual_boundaries : D 5 = 20 ∧ D 6 = 32 ∧ D 7 = 44 ∧ D 8 = 56 := by sorry

theorem actual_degrees :
    d 5 = 20 ∧ d 6 = 32 - 2 * bit (Gap 6 32) ∧ d 7 = 44 - 2 * bit (Gap 7 44) ∧
    d 8 = 56 - bit (Gap 8 56) := by sorry

theorem first_actual :
    (2 * d 6 ≤ d 5 + d 7 ↔ 2 * bit (Gap 6 32) ≥ bit (Gap 7 44)) ∧
    (2 * d 6 ≤ d 5 + d 7 ↔ (Gap 7 44 → Gap 6 32)) := by sorry

theorem second_actual :
    (2 * d 7 ≤ d 6 + d 8 ↔ 4 * bit (Gap 7 44) ≥ 2 * bit (Gap 6 32) + bit (Gap 8 56)) ∧
    (2 * d 7 ≤ d 6 + d 8 ↔ (Gap 6 32 ∨ Gap 8 56 → Gap 7 44)) := by sorry

theorem simultaneous_actual :
    (2 * d 6 ≤ d 5 + d 7 ∧ 2 * d 7 ≤ d 6 + d 8) ↔
    bit (Gap 6 32) = bit (Gap 7 44) ∧ bit (Gap 7 44) ≥ bit (Gap 8 56) := by sorry

theorem triples_actual :
    (2 * d 6 ≤ d 5 + d 7 ∧ 2 * d 7 ≤ d 6 + d 8) ↔
    (d 6, d 7, d 8) = (32, 44, 56) ∨ (d 6, d 7, d 8) = (30, 42, 56) ∨
      (d 6, d 7, d 8) = (30, 42, 55) := by sorry

theorem density_windows :
    (d 6 = 30 ∨ d 6 = 32) ∧ (d 7 = 42 ∨ d 7 = 44) ∧ (d 8 = 55 ∨ d 8 = 56) := by sorry

end MF25.LocalConvexity.Circuits

/-! ## The degree-44 chart with both guards
Lists hold coefficients in increasing order. Multiplication is the full
convolution, with no degree truncation. -/
namespace MultiplicationBudget.Degree30
def padd {R : Type*} [Add R] : List R → List R → List R
  | [], b => b
  | a, [] => a
  | a::as, b::bs => (a+b) :: padd as bs

def pscale {R : Type*} [Mul R] (a : R) (b : List R) := b.map (a * ·)

def pmul {R : Type*} [Zero R] [Add R] [Mul R] : List R → List R → List R
  | [], _ => []
  | a::as, b => padd (pscale a b) (0 :: pmul as b)
end MultiplicationBudget.Degree30
namespace MF25.SevenFlag
open MultiplicationBudget.Degree30
def flagLin {A : Type*} [Add A] [Mul A] : List A → List (List A) → List A
  | a::as, p::ps => padd (pscale a p) (flagLin as ps)
  | _, _ => []

def flagQ {A : Type*} [Zero A] [One A] (w : Fin 45 → A) : List A := [0,0,0,w 0,1]
def flagR {A : Type*} [Zero A] [One A] [Add A] (w : Fin 45 → A) : List A :=
  [0,0,0,w 3,0,w 2,w 1,w 0+w 0,1]

def flag44Parts {A : Type*} [Zero A] [One A] [Add A] [Mul A] [Neg A]
    (w : Fin 45 → A) : List A × List A :=
  let X : List A := [0,1]
  let X2 : List A := [0,0,1]
  let Q := flagQ w
  let R := flagR w
  let T := [X,X2,Q,R]
  let H := pmul (padd R (flagLin [w 4,w 5,w 6] [X,X2,Q]))
    (padd Q (flagLin [w 7,w 8] [X,X2]))
  let B1 := pmul (padd H (flagLin [w 9,w 10,w 11,w 12] T))
    (padd H (flagLin [w 13,w 14,w 15,w 16] T))
  let B2 := pmul (padd H (flagLin [w 17,w 18,w 19,w 20] T))
    (padd H (flagLin [w 21,w 22,w 23,w 24] T))
  let D := padd B2 (pscale (-1) B1)
  let W := [[1],X,X2,Q,R,H]
  let F := padd (padd B1 (pscale (w 25) D)) (flagLin [w 27,w 28,w 29,w 30,w 31,w 32] W)
  let G := padd D (flagLin [w 33,w 34,w 35,w 36,w 37,w 38] W)
  let Y := padd (pscale (w 26) (pmul F G)) (flagLin [w 39,w 40,w 41,w 42,w 43,w 44] W)
  (Y,D)

def flag44Values {A : Type*} [Zero A] [One A] [Add A] [Mul A] [Neg A]
    (w : Fin 45 → A) (i : Fin 45) : A := (flag44Parts w).1[i.val]?.getD 0

def flag44Lambda {A : Type*} [Zero A] [One A] [Add A] [Mul A] [Neg A]
    (w : Fin 45 → A) : A := (flag44Parts w).2[20]?.getD 0

open Set MultiplicationBudget MultiplicationBudget.AlgebraicBoundary Ch6Upper.TypicalCost
section
/-- Preserve the original numeral instance from the chart module. -/
@[local instance 2000] theorem flag44HasChart._proof_1 :
    @NeZero ℕ (@Zero.ofOfNat0 ℕ (instOfNatNat (nat_lit 0))) (44 + 1) := Nat.instNeZeroSucc
def flag44HasChart (y : Fin 45 → ℝ) : Prop :=
  ∃ x : Fin 45 → ℝ, flag44Lambda x ≠ 0 ∧ x 26 ≠ 0 ∧
    ∀ i, flag44Values x i = y i
end
def guardedOutputs : Set (Fin 45 → ℝ) :=
  {y | y (Fin.last 44) ≠ 0 ∧ flag44HasChart y}

theorem guarded_subset : guardedOutputs ⊆ exactOutputs 7 44 := by sorry

theorem degree44_density_iff :
    DenseAt 7 44 ↔
      ∀ y : Fin 45 → ℝ, y (Fin.last 44) ≠ 0 → y ∈ closure guardedOutputs := by sorry

theorem degree44_no_gap_iff :
    H 7 44 = ∅ ↔
      ∀ y : Fin 45 → ℝ, y (Fin.last 44) ≠ 0 → y ∈ closure guardedOutputs := by sorry

theorem guarded_rational_control {k : ℕ}
    (p q : Fin k → MvPolynomial (Fin 45) ℝ) (hq : ∀ i, q i ≠ 0) :
    ∃ C : MvPolynomial (Fin 45) ℝ, C ≠ 0 ∧
      IsOpen {y | MvPolynomial.eval y C ≠ 0} ∧ Dense {y | MvPolynomial.eval y C ≠ 0} ∧
      ∀ y : Fin 45 → ℝ, MvPolynomial.eval y C ≠ 0 →
        (y ∈ exactOutputs 7 44 ↔ y ∈ guardedOutputs) ∧
        {x : Fin 45 → ℝ | flag44Values x = y}.Finite ∧
        ∃ W : Set (Fin 45 → ℝ), IsOpen W ∧ y ∈ W ∧ W ⊆ {u | MvPolynomial.eval u C ≠ 0} ∧
          ∃ M : ℝ, 0 < M ∧ ∀ u ∈ W, ∀ x : Fin 45 → ℝ, flag44Values x = u →
            (∀ j, |x j| ≤ M) ∧ flag44Lambda x ≠ 0 ∧ |1 / flag44Lambda x| ≤ M ∧
            x 26 ≠ 0 ∧ |1 / x 26| ≤ M ∧
            ∀ i : Fin k, MvPolynomial.eval x (q i) ≠ 0 ∧
              |MvPolynomial.eval x (p i) / MvPolynomial.eval x (q i)| ≤ M := by sorry

end MF25.SevenFlag


set_option maxRecDepth 22000
set_option maxHeartbeats 5000000
/-! ## The full degree-56 model and its Euclidean spherical error
The linear space starts at the span of 1 and X. Each new gate augments it
by a product of two freely selected elements. The final polynomial must
have nonzero leading coefficient in degree 56. -/
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module
open scoped Polynomial
abbrev Reg := Submodule ℝ ℝ[X]

abbrev augment (V : Reg) (p : ℝ[X]) : Reg := V ⊔ ℝ ∙ p

abbrev initial : Reg := augment (ℝ ∙ (1 : ℝ[X])) X

inductive Program (U : Reg) : ℕ → Reg → Prop
  | start : Program U 0 U
  | gate {n : ℕ} {V : Reg} {p q : ℝ[X]} :
      Program U n V → p ∈ V → q ∈ V → Program U (n+1) (augment V (p*q))

end StructureCompetition.PencilSelection
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
def Output (V : Reg) (n : ℕ) (p : ℝ[X]) :=
  ∃ W, Program V n W ∧ p ∈ W
abbrev VectorAt (d : ℕ) := Fin (d+1) → ℝ
def make {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∑ i : Fin n, C (x i) * X^(i:ℕ)
end StructureCompetition.IsolatedGaps

namespace MF25.ChapterSix.UpperComplete
open Set Polynomial StructureCompetition.PencilSelection StructureCompetition.IsolatedGaps
def full56 : Set (VectorAt 56) :=
  {x | (make x).coeff 56 ≠ 0 ∧ Output initial 8 (make x)}
end MF25.ChapterSix.UpperComplete
namespace MultiplicationBudget.DropUnion
abbrev AvoidEucl (n:ℕ):=EuclideanSpace ℝ (Fin n)
def avoidDecode {n:ℕ} (z:AvoidEucl n):Fin n → ℝ:=fun i=>z i
end MultiplicationBudget.DropUnion

namespace Ch6Upper.Plane56.ThinError
open Set Metric MultiplicationBudget.DropUnion StructureCompetition.IsolatedGaps
open MF25.ChapterSix.UpperComplete
variable {d : ℕ}
def peak (K : Set (AvoidEucl (d+1))) : ℝ :=
  sSup ((fun z => infDist z K) '' sphere 0 1)
def lift (S : Set (VectorAt d)) : Set (AvoidEucl (d+1)) := avoidDecode ⁻¹' S
def completed (S : Set (VectorAt d)) := closure (lift S)
def allError := peak (completed full56)
end Ch6Upper.Plane56.ThinError

namespace MF25.ChapterSix.Quartic
open Set Metric
abbrev Base := EuclideanSpace ℝ (Fin 51) -- N5,...,N54 and B
abbrev Full := WithLp 2 (Base × ℝ) -- x=(h,B); last factor A
def pair (x : Base) (a : ℝ) : Full := WithLp.toLp 2 (x,a)
end MF25.ChapterSix.Quartic
namespace MF25.ChapterSix.HistoryJets
open Set Metric MF25.ChapterSix.Quartic
/-- Keep the exponent 2 in this Euclidean norm tied to the original module. -/
@[local instance 2001] theorem unitBox56._proof_1 : Nat.AtLeastTwo (1 + 1) :=
  @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)
def unitBox56 : Set Base := WithLp.toLp 2 '' {x : Fin 51 → ℝ | ∀ i, x i ∈ Icc (-1) 1}
end MF25.ChapterSix.HistoryJets

namespace MF25.ChapterSix.HistoryJets
inductive HLabel where | h17 | h18 | h22 | h23 | h24 | h25 | h28 | h29 | h30 | h31 | h35
  | h36 | h37 | h38 | h39 | h40 | h41 | h42 | h43 | h44 | h46
inductive TLabel where | t32 | t45 | t47 | t48 | t49 | t52 | t53 | t54 | t55 | t56 | t57
end MF25.ChapterSix.HistoryJets

namespace Book06.Quartic
open Polynomial Set Metric MF25.ChapterSix.HistoryJets
abbrev P := Polynomial ℝ
abbrev Parameters := ℕ → ℕ → ℕ → ℝ
/-- Start with the constant coefficient and add the listed terms in order.
The index of a register identifies its weight, including in a cancellation. -/
def mix (w : ℕ → ℝ) (xs : List (ℕ × P)) : P :=
  xs.foldl (fun s z => s + C (w z.1) * z.2) (C (w 0) * 1)
def square (v : Parameters) : P := (X + C (v 1 0 0)) * (X + C (v 1 1 0))
def fourth (v : Parameters) : P :=
  (square v + (C (v 2 0 0) + C (v 2 0 1) * X)) *
  (square v + (C (v 2 1 0) + C (v 2 1 1) * X))
/-! ### The 21 horizontal and 11 tilted polynomial programs
Each subscript indicates the degree slot. The first two products are shared
by the templates. An explicit subtraction retains a lower register after
cancellation. The last line is a free readout of all available registers. -/
def h17 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p12 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p24 := (p12 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p12 + mix (v 5 1) [(1,X),(2,p2),(4,p4),(8,p8)])
  let p16 := (p12 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8)]) *
    (p12 + (mix (v 6 1) [(1,X),(2,p2),(4,p4)] + (C ((v 5 0 8 + v 5 1 8) - (v 6 0 8)) * p8))) - p24
  let p32 := (p16 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)]) * (p16 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)])
  let p56 := (p32 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16),(24,p24)]) *
    (p24 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16),(24,p24),(32,p32),(56,p56)]
def h18 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p12 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p16 := (p12 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p4 + mix (v 5 1) [(1,X),(2,p2)])
  let p32 := (p16 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)]) * (p16 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)])
  let p24 := (p16 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)]) *
    (p16 + (mix (v 7 1) [(1,X),(2,p2),(4,p4),(8,p8)] + (C ((v 6 0 12 + v 6 1 12) - (v 7 0 12)) * p12))) - p32
  let p56 := (p32 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16),(24,p24)]) *
    (p24 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16),(24,p24),(32,p32),(56,p56)]
def h22 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p16 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p8 + mix (v 4 1) [(1,X),(2,p2),(4,p4)])
  let p24 := (p16 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p8 + mix (v 5 1) [(1,X),(2,p2),(4,p4)])
  let p48 := (p24 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8),(16,p16)]) * (p24 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(8,p8),(16,p16)])
  let p28 := (p24 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(16,p16)]) *
    (p24 + ((mix (v 7 1) [(1,X),(2,p2),(4,p4)] +
      (C (((v 6 0 8 + v 6 1 8) - (v 7 0 8)) + (v 6 0 16 * v 6 1 16 - v 7 0 16 * ((v 6 0 16 + v 6 1 16) - (v 7 0 16)))) * p8)) +
      (C ((v 6 0 16 + v 6 1 16) - (v 7 0 16)) * p16))) - p48
  let p56 := (p28 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(16,p16),(24,p24)]) *
    (p28 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8),(16,p16),(24,p24)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(16,p16),(24,p24),(28,p28),(48,p48),(56,p56)]
def h23 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p12 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p24 := (p12 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p12 + mix (v 5 1) [(1,X),(2,p2),(4,p4),(8,p8)])
  let p16 := (p12 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8)]) *
    (p12 + (mix (v 6 1) [(1,X),(2,p2),(4,p4)] + (C ((v 5 0 8 + v 5 1 8) - (v 6 0 8)) * p8))) - p24
  let p40 := (p24 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16)]) *
    (p16 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)])
  let p56 := (p40 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16),(24,p24)]) *
    (p16 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16),(24,p24),(40,p40),(56,p56)]
def h24 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p12 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p24 := (p12 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p12 + mix (v 5 1) [(1,X),(2,p2),(4,p4),(8,p8)])
  let p16 := (p12 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8)]) *
    (p12 + (mix (v 6 1) [(1,X),(2,p2),(4,p4)] + (C ((v 5 0 8 + v 5 1 8) - (v 6 0 8)) * p8))) - p24
  let p28 := (p16 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)]) * (p12 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(8,p8)])
  let p56 := (p28 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16),(24,p24)]) *
    (p28 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16),(24,p24)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16),(24,p24),(28,p28),(56,p56)]
def h25 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p12 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p16 := (p12 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p4 + mix (v 5 1) [(1,X),(2,p2)])
  let p28 := (p16 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)]) * (p12 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(8,p8)])
  let p24 := (p16 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)]) * (p12 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(8,p8)]) - p28
  let p56 := (p28 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16),(24,p24)]) *
    (p28 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16),(24,p24)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16),(24,p24),(28,p28),(56,p56)]
def h28 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p16 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p8 + mix (v 4 1) [(1,X),(2,p2),(4,p4)])
  let p20 := (p16 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p4 + mix (v 5 1) [(1,X),(2,p2)])
  let p40 := (p20 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8),(16,p16)]) * (p20 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(8,p8),(16,p16)])
  let p36 := (p20 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(16,p16)]) *
    (p20 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(8,p8),(16,p16)]) - p40
  let p56 := (p40 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(16,p16),(20,p20),(36,p36)]) *
    (p16 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(16,p16),(20,p20),(36,p36),(40,p40),(56,p56)]
def h29 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p16 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p8 + mix (v 4 1) [(1,X),(2,p2),(4,p4)])
  let p20 := (p16 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p4 + mix (v 5 1) [(1,X),(2,p2)])
  let p40 := (p20 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8),(16,p16)]) * (p20 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(8,p8),(16,p16)])
  let p36 := (p20 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(16,p16)]) *
    (p20 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(8,p8),(16,p16)]) - p40
  let p56 := (p36 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(16,p16),(20,p20)]) *
    (p20 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8),(16,p16)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(16,p16),(20,p20),(36,p36),(40,p40),(56,p56)]
def h30 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p12 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p20 := (p12 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p8 + mix (v 5 1) [(1,X),(2,p2),(4,p4)])
  let p16 := (p12 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p8 + mix (v 6 1) [(1,X),(2,p2),(4,p4)]) - p20
  let p40 := (p20 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16)]) *
    (p20 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16)])
  let p56 := (p40 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16),(20,p20)]) *
    (p16 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16),(20,p20),(40,p40),(56,p56)]
def h31 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p12 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p20 := (p12 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p8 + mix (v 5 1) [(1,X),(2,p2),(4,p4)])
  let p16 := (p12 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p8 + mix (v 6 1) [(1,X),(2,p2),(4,p4)]) - p20
  let p36 := (p20 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16)]) *
    (p16 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)])
  let p56 := (p36 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16),(20,p20)]) *
    (p20 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16),(20,p20),(36,p36),(56,p56)]
def h35 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p12 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p24 := (p12 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p12 + mix (v 5 1) [(1,X),(2,p2),(4,p4),(8,p8)])
  let p48 := (p24 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)]) * (p24 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)])
  let p36 := (p24 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)]) *
    (p24 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)]) - p48
  let p56 := (p48 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(24,p24),(36,p36)]) *
    (p8 + mix (v 8 1) [(1,X),(2,p2),(4,p4)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(24,p24),(36,p36),(48,p48),(56,p56)]
def h36 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p12 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p24 := (p12 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p12 + mix (v 5 1) [(1,X),(2,p2),(4,p4),(8,p8)])
  let p48 := (p24 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)]) * (p24 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)])
  let p32 := (p24 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)]) *
    (p24 + (mix (v 7 1) [(1,X),(2,p2),(4,p4),(8,p8)] + (C ((v 6 0 12 + v 6 1 12) - (v 7 0 12)) * p12))) - p48
  let p56 := (p32 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(24,p24)]) *
    (p24 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(24,p24),(32,p32),(48,p48),(56,p56)]
def h37 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p12 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p24 := (p12 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p12 + mix (v 5 1) [(1,X),(2,p2),(4,p4),(8,p8)])
  let p48 := (p24 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)]) * (p24 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)])
  let p28 := (p24 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)]) *
    (p24 + ((mix (v 7 1) [(1,X),(2,p2),(4,p4)] + (C ((v 6 0 8 + v 6 1 8) - (v 7 0 8)) * p8)) + (C ((v 6 0 12 + v 6 1 12) - (v 7 0 12)) * p12))) - p48
  let p56 := (p28 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(24,p24)]) *
    (p28 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(24,p24)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(24,p24),(28,p28),(48,p48),(56,p56)]
def h38 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p12 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p24 := (p12 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p12 + mix (v 5 1) [(1,X),(2,p2),(4,p4),(8,p8)])
  let p20 := (p12 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p12 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(8,p8)]) - p24
  let p48 := (p24 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20)]) *
    (p24 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20)])
  let p56 := (p48 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20),(24,p24)]) *
    (p8 + mix (v 8 1) [(1,X),(2,p2),(4,p4)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20),(24,p24),(48,p48),(56,p56)]
def h39 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p12 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p24 := (p12 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p12 + mix (v 5 1) [(1,X),(2,p2),(4,p4),(8,p8)])
  let p20 := (p12 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p12 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(8,p8)]) - p24
  let p44 := (p24 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20)]) *
    (p20 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)])
  let p56 := (p44 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20),(24,p24)]) *
    (p12 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20),(24,p24),(44,p44),(56,p56)]
def h40 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p12 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p24 := (p12 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p12 + mix (v 5 1) [(1,X),(2,p2),(4,p4),(8,p8)])
  let p20 := (p12 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p12 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(8,p8)]) - p24
  let p36 := (p24 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20)]) * (p12 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(8,p8)])
  let p56 := (p36 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20),(24,p24)]) *
    (p20 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20),(24,p24),(36,p36),(56,p56)]
def h41 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p12 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p24 := (p12 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p12 + mix (v 5 1) [(1,X),(2,p2),(4,p4),(8,p8)])
  let p20 := (p12 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p12 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(8,p8)]) - p24
  let p32 := (p24 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20)]) * (p8 + mix (v 7 1) [(1,X),(2,p2),(4,p4)])
  let p56 := (p32 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20),(24,p24)]) *
    (p24 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20),(24,p24),(32,p32),(56,p56)]
def h42 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p12 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p24 := (p12 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p12 + mix (v 5 1) [(1,X),(2,p2),(4,p4),(8,p8)])
  let p20 := (p12 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p12 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(8,p8)]) - p24
  let p32 := (p20 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)]) * (p12 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(8,p8)])
  let p56 := (p32 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20),(24,p24)]) *
    (p24 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20),(24,p24),(32,p32),(56,p56)]
def h43 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p12 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p24 := (p12 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p12 + mix (v 5 1) [(1,X),(2,p2),(4,p4),(8,p8)])
  let p20 := (p12 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p12 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(8,p8)]) - p24
  let p28 := (p24 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20)]) * (p4 + mix (v 7 1) [(1,X),(2,p2)])
  let p56 := (p28 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20),(24,p24)]) *
    (p28 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20),(24,p24)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20),(24,p24),(28,p28),(56,p56)]
def h44 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p12 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p24 := (p12 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p12 + mix (v 5 1) [(1,X),(2,p2),(4,p4),(8,p8)])
  let p20 := (p12 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p12 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(8,p8)]) - p24
  let p28 := (p20 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)]) * (p8 + mix (v 7 1) [(1,X),(2,p2),(4,p4)])
  let p56 := (p28 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20),(24,p24)]) *
    (p28 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20),(24,p24)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20),(24,p24),(28,p28),(56,p56)]
def h46 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p12 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p20 := (p12 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p8 + mix (v 5 1) [(1,X),(2,p2),(4,p4)])
  let p40 := (p20 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)]) * (p20 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)])
  let p28 := (p20 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)]) *
    (p20 + (mix (v 7 1) [(1,X),(2,p2),(4,p4),(8,p8)] + (C ((v 6 0 12 + v 6 1 12) - (v 7 0 12)) * p12))) - p40
  let p56 := (p28 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20)]) *
    (p28 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20),(28,p28),(40,p40),(56,p56)]
def t32 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p6 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p2 + mix (v 3 1) [(1,X)])
  let p8 := (p6 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p2 + mix (v 4 1) [(1,X)])
  let p16 := (p8 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(6,p6)]) * (p8 + mix (v 5 1) [(1,X),(2,p2),(4,p4),(6,p6)])
  let p32 := (p16 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(6,p6),(8,p8)]) * (p16 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(6,p6),(8,p8)])
  let p24 := (p16 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(6,p6),(8,p8)]) *
    (p16 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(6,p6),(8,p8)]) - p32
  let p56 := (p32 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(6,p6),(8,p8),(16,p16),(24,p24)]) *
    (p24 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(6,p6),(8,p8),(16,p16)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(6,p6),(8,p8),(16,p16),(24,p24),(32,p32),(56,p56)]
def t45 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p12 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p24 := (p12 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p12 + mix (v 5 1) [(1,X),(2,p2),(4,p4),(8,p8)])
  let p14 := (p12 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8)]) *
    (p12 + ((mix (v 6 1) [(1,X),(2,p2)] +
      (C (((((v 5 0 4) + (v 5 1 4) - (v 6 0 4))) + ((v 5 0 8)*(v 5 1 8) - (v 6 0 8)*(((v 5 0 8) + (v 5 1 8) - (v 6 0 8)))))) * p4)) +
      (C (((v 5 0 8) + (v 5 1 8) - (v 6 0 8))) * p8))) - p24
  let p28 := (p14 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)]) * (p14 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)])
  let p56 := (p28 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(14,p14),(24,p24)]) *
    (p28 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(14,p14),(24,p24)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(14,p14),(24,p24),(28,p28),(56,p56)]
def t47 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p12 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p14 := (p12 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p2 + mix (v 5 1) [(1,X)])
  let p28 := (p14 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)]) * (p14 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)])
  let p26 := (p14 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)]) *
    (p14 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)]) - p28
  let p56 := (p28 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(14,p14),(26,p26)]) *
    (p28 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(14,p14),(26,p26)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(14,p14),(26,p26),(28,p28),(56,p56)]
def t48 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p10 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p2 + mix (v 4 1) [(1,X)])
  let p14 := (p10 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p4 + mix (v 5 1) [(1,X),(2,p2)])
  let p28 := (p14 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8),(10,p10)]) * (p14 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(8,p8),(10,p10)])
  let p24 := (p14 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(10,p10)]) *
    (p14 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(8,p8),(10,p10)]) - p28
  let p56 := (p28 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(10,p10),(14,p14),(24,p24)]) *
    (p28 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8),(10,p10),(14,p14),(24,p24)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(10,p10),(14,p14),(24,p24),(28,p28),(56,p56)]
def t49 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p6 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p2 + mix (v 3 1) [(1,X)])
  let p8 := (p6 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p2 + mix (v 4 1) [(1,X)])
  let p14 := (p8 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(6,p6)]) * (p6 + mix (v 5 1) [(1,X),(2,p2),(4,p4)])
  let p28 := (p14 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(6,p6),(8,p8)]) * (p14 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(6,p6),(8,p8)])
  let p22 := (p14 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(6,p6),(8,p8)]) *
    (p14 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(6,p6),(8,p8)]) - p28
  let p56 := (p28 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(6,p6),(8,p8),(14,p14),(22,p22)]) *
    (p28 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(6,p6),(8,p8),(14,p14),(22,p22)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(6,p6),(8,p8),(14,p14),(22,p22),(28,p28),(56,p56)]
def t52 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p6 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p2 + mix (v 3 1) [(1,X)])
  let p10 := (p6 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p20 := (p10 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(6,p6)]) * (p10 + mix (v 5 1) [(1,X),(2,p2),(4,p4),(6,p6)])
  let p16 := (p10 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(6,p6)]) * (p10 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(6,p6)]) - p20
  let p40 := (p20 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(6,p6),(10,p10),(16,p16)]) *
    (p20 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(6,p6),(10,p10),(16,p16)])
  let p56 := (p40 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(6,p6),(10,p10),(16,p16),(20,p20)]) *
    (p16 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(6,p6),(10,p10)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(6,p6),(10,p10),(16,p16),(20,p20),(40,p40),(56,p56)]
def t53 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p6 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p2 + mix (v 3 1) [(1,X)])
  let p10 := (p6 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p20 := (p10 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(6,p6)]) * (p10 + mix (v 5 1) [(1,X),(2,p2),(4,p4),(6,p6)])
  let p16 := (p10 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(6,p6)]) * (p10 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(6,p6)]) - p20
  let p36 := (p20 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(6,p6),(10,p10),(16,p16)]) *
    (p16 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(6,p6),(10,p10)])
  let p56 := (p36 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(6,p6),(10,p10),(16,p16),(20,p20)]) *
    (p20 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(6,p6),(10,p10),(16,p16)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(6,p6),(10,p10),(16,p16),(20,p20),(36,p36),(56,p56)]
def t54 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p6 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p2 + mix (v 3 1) [(1,X)])
  let p10 := (p6 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p14 := (p10 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(6,p6)]) * (p4 + mix (v 5 1) [(1,X),(2,p2)])
  let p28 := (p14 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(6,p6),(10,p10)]) * (p14 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(6,p6),(10,p10)])
  let p24 := (p14 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(6,p6),(10,p10)]) *
    (p14 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(6,p6),(10,p10)]) - p28
  let p56 := (p28 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(6,p6),(10,p10),(14,p14),(24,p24)]) *
    (p28 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(6,p6),(10,p10),(14,p14),(24,p24)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(6,p6),(10,p10),(14,p14),(24,p24),(28,p28),(56,p56)]
def t55 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p6 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p2 + mix (v 3 1) [(1,X)])
  let p7 := (p6 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (X + mix (v 4 1) [])
  let p14 := (p7 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(6,p6)]) * (p7 + mix (v 5 1) [(1,X),(2,p2),(4,p4),(6,p6)])
  let p28 := (p14 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(6,p6),(7,p7)]) * (p14 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(6,p6),(7,p7)])
  let p21 := (p14 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(6,p6),(7,p7)]) *
    (p14 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(6,p6),(7,p7)]) - p28
  let p56 := (p28 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(6,p6),(7,p7),(14,p14),(21,p21)]) *
    (p28 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(6,p6),(7,p7),(14,p14),(21,p21)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(6,p6),(7,p7),(14,p14),(21,p21),(28,p28),(56,p56)]
def t56 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p5 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (X + mix (v 3 1) [])
  let p10 := (p5 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p5 + mix (v 4 1) [(1,X),(2,p2),(4,p4)])
  let p14 := (p10 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(5,p5)]) * (p4 + mix (v 5 1) [(1,X),(2,p2)])
  let p28 := (p14 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(5,p5),(10,p10)]) * (p14 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(5,p5),(10,p10)])
  let p24 := (p14 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(5,p5),(10,p10)]) *
    (p14 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(5,p5),(10,p10)]) - p28
  let p56 := (p28 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(5,p5),(10,p10),(14,p14),(24,p24)]) *
    (p28 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(5,p5),(10,p10),(14,p14),(24,p24)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(5,p5),(10,p10),(14,p14),(24,p24),(28,p28),(56,p56)]
def t57 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p5 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (X + mix (v 3 1) [])
  let p9 := (p5 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p14 := (p9 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(5,p5)]) * (p5 + mix (v 5 1) [(1,X),(2,p2),(4,p4)])
  let p28 := (p14 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(5,p5),(9,p9)]) * (p14 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(5,p5),(9,p9)])
  let p23 := (p14 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(5,p5),(9,p9)]) *
    (p14 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(5,p5),(9,p9)]) - p28
  let p56 := (p28 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(5,p5),(9,p9),(14,p14),(23,p23)]) *
    (p28 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(5,p5),(9,p9),(14,p14),(23,p23)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(5,p5),(9,p9),(14,p14),(23,p23),(28,p28),(56,p56)]
def horizontal : HLabel → Parameters → P
  | .h17 => h17
  | .h18 => h18
  | .h22 => h22
  | .h23 => h23
  | .h24 => h24
  | .h25 => h25
  | .h28 => h28
  | .h29 => h29
  | .h30 => h30
  | .h31 => h31
  | .h35 => h35
  | .h36 => h36
  | .h37 => h37
  | .h38 => h38
  | .h39 => h39
  | .h40 => h40
  | .h41 => h41
  | .h42 => h42
  | .h43 => h43
  | .h44 => h44
  | .h46 => h46
def tilted : TLabel → Parameters → P
  | .t32 => t32
  | .t45 => t45
  | .t47 => t47
  | .t48 => t48
  | .t49 => t49
  | .t52 => t52
  | .t53 => t53
  | .t54 => t54
  | .t55 => t55
  | .t56 => t56
  | .t57 => t57
end Book06.Quartic

namespace Book06.Quartic
open Set Metric Polynomial MF25.ChapterSix.Quartic MF25.ChapterSix.HistoryJets
open Ch6Upper Ch6Upper.Plane56.ThinError
/-! The coordinates are 5 through 54 followed by 3, with 4 as the
free height. Take the supremum of the tilted distance along the vertical line. -/
open MF25.ChapterSix.UpperComplete
section
/-- Keep the exponent 2 in this Euclidean norm tied to the original module. -/
@[local instance 2001] theorem projectBase._proof_1 : Nat.AtLeastTwo (1 + 1) :=
  @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)
def projectBase (p : P) : Base := WithLp.toLp 2 fun i : Fin 51 =>
    if i.val = 50 then p.coeff 3 else p.coeff (i.val + 5)
def project (p : P) : Full := pair (projectBase p) (p.coeff 4)
def normalized (p : P) : Prop := p.coeff 56 = 1 ∧ p.coeff 55 = 0
def rawHorizontal : Set Full :=
    {z | ∃ (l : HLabel) (v : Parameters), normalized (horizontal l v) ∧ project (horizontal l v) = z}
def horizontalBases : Set Base := WithLp.fst '' rawHorizontal
def rawTilted : Set Full :=
    {z | ∃ (l : TLabel) (v : Parameters), normalized (tilted l v) ∧ project (tilted l v) = z}
def eL56 (x : Base) : ℝ := ⨆ a : ℝ, infDist (pair x a) (closure rawTilted)
def eH56 (x : Base) : ℝ := infDist x (closure horizontalBases)
def jointValue : ℝ := sSup ((fun y => min (eH56 y) (eL56 y)) '' unitBox56)

def jointBoundary56 : Set Full := closure (rawHorizontal ∪ rawTilted)
abbrev Pt := ℝ × ℝ
abbrev Upper := Fin 50 → ℝ
def baseAt (h : Upper) (b : ℝ) : Base := WithLp.toLp 2 fun i : Fin 51 =>
  if hi : i.val < 50 then h ⟨i.val,hi⟩ else b
def atPlane (h : Upper) (p : Pt) : Full := pair (baseAt h p.2) p.1
end
def tiltSlice (h : Upper) : Set Pt := atPlane h ⁻¹' closure rawTilted
def horizSlice (h : Upper) : Set ℝ := baseAt h ⁻¹' closure horizontalBases
def chamber (h : Upper) (p : Pt) := connectedComponentIn (tiltSlice h)ᶜ p
def projection (h : Upper) (p : Pt) := Prod.snd '' chamber h p
def vacancy (h : Upper) (b : ℝ) := connectedComponentIn (horizSlice h)ᶜ b
def overlap (h : Upper) (p : Pt) (b : ℝ) := projection h p ∩ vacancy h b

theorem eL56_bounded (x : Base) :
    BddAbove (range (fun a : ℝ => infDist (pair x a) (closure rawTilted))) := by sorry

theorem eH56_lipschitz : LipschitzWith 1 eH56 := by sorry

theorem eL56_lipschitz : LipschitzWith 1 eL56 := by sorry

theorem normalized_degree56_error (x : Base) :
    (⨆ a : ℝ, infDist (pair x a) jointBoundary56) =
    min (eH56 x) (eL56 x) := by sorry

theorem actual_J56_attained :
    ∃ x ∈ unitBox56, IsGreatest ((fun z=>min (eH56 z) (eL56 z)) '' unitBox56)
       (⨆ a : ℝ, infDist (pair x a) jointBoundary56) := by sorry

theorem joint_max :
    IsGreatest ((fun y => min (eH56 y) (eL56 y)) '' unitBox56) jointValue := by sorry

theorem comparison_with_entire_image :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      c * allError^(53/2:ℝ) ≤ jointValue ∧ jointValue ≤ C * allError := by sorry

theorem reduced_gap : 0 < jointValue ↔ (TypicalCost.H 8 56).Nonempty := by sorry

theorem original_density_iff : Dense full56 ↔ jointBoundary56 = univ := by sorry

theorem target_gap (x : TypicalCost.Targets 56) :
    x ∈ TypicalCost.H 8 56 ↔ x.val ∉ closure full56 := by sorry

theorem degree56_gap_iff_overlap :
    (TypicalCost.H 8 56).Nonempty ↔
    ∃ (h : Upper) (p : Pt) (b : ℝ), (overlap h p b).Nonempty := by sorry

theorem positive_error_iff_overlap : 0 < allError ↔
    ∃ (h : Upper) (p : Pt) (b : ℝ), (overlap h p b).Nonempty := by sorry

theorem degree56_typical_iff : 8 < TypicalCost.tau 56 (by decide) ↔
    ∃ (h : Upper) (p : Pt) (b : ℝ), (overlap h p b).Nonempty := by sorry

end Book06.Quartic
