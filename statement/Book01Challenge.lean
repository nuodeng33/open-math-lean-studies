module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

/-!
# Exact evaluation and two closures

Chapter 1 of Structural Competition in Computation, second edition.
Linear combinations cost nothing. Each product costs one gate. The first
group gives exact costs and a forbidden degree. The second group separates
full-output closure in 65 coordinates from closure taken only after fixing
the exact output degree. The real threshold at budget six is left as a
disjunction. The closing lemmas concern normal forms and the local and
algebraic tools for upper and lower bounds.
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

def allowedSix (d : ℕ) : Prop := d ≤ 28 ∨ d ∈ ([30,32,33,34,36,40,48,64] : List ℕ)

end MultiplicationBudget

namespace MultiplicationBudget
open Polynomial

noncomputable def inputs (K : Type*) [Field K] : Space K := Submodule.span K {1, X}

variable {K : Type*} [Field K]

/-- Every real polynomial of degree exactly 30 has minimum cost six. -/
theorem minimal_cost_degree_thirty (p : ℝ[X]) (hp : p.natDegree = 30) :
    Computes (inputs ℝ) 6 p ∧ ∀ k, Computes (inputs ℝ) k p → 6 ≤ k := by sorry

/-- Every real polynomial of degree exactly 31 has minimum cost seven. -/
theorem minimal_cost_degree_thirty_one (p : ℝ[X]) (hd : p.natDegree = 31) :
    Computes (inputs ℝ) 7 p ∧ ∀ n, Computes (inputs ℝ) n p → 7 ≤ n := by sorry

/-- A necessary degree list over any field for programs starting with linear data. -/
theorem degree_allowed_at_most_six {V : Space K} {p : K[X]} {n : ℕ}
    (nle : n ≤ 6) (linear : ∀ v ∈ V, v.natDegree ≤ 1)
    (prog : Computes V n p) : allowedSix p.natDegree := by sorry

/-- Degree 31 is impossible with at most six products over any field. -/
theorem no_degree_31_at_most_six {V : Space K} {p : K[X]} {n : ℕ}
    (nle : n ≤ 6) (linear : ∀ v ∈ V, v.natDegree ≤ 1)
    (prog : Computes V n p) : p.natDegree ≠ 31 := by sorry

/-- Degree 29 is also excluded by the degree list. -/
theorem no_degree_29_at_most_six {V : Space K} {p : K[X]} {n : ℕ}
    (nle : n ≤ 6) (linear : ∀ v ∈ V, v.natDegree ≤ 1)
    (prog : Computes V n p) : p.natDegree ≠ 29 := by sorry

/-- Every degree-32 polynomial in the square of the input uses at most six products. -/
theorem six_products_cover_even_degree_thirty_two (p : ℝ[X]) (hp : p.natDegree = 32)
    (heven : ∃ q : ℝ[X], p = q.comp (X^2)) : Computes (inputs ℝ) 6 p := by sorry

/-- Fix the noncubic coefficients with nonzero leading term. Both cubic tails are attainable at six products. -/
theorem six_products_match_non_cubic_coefficients (v : Fin 33→ℝ) (lead : v (Fin.last 32)≠0) :
    ∃ N : ℝ, 0<N ∧ ∀ b : ℝ, N < |b| → ∃ q : ℝ[X],
      q.natDegree=32 ∧ Computes (inputs ℝ) 6 q ∧
      ∀ i : Fin 33, q.coeff i = if i.val=3 then b else v i := by sorry

/-- Seven products suffice for every real polynomial of degree 32. -/
theorem seven_products_cover_degree_thirty_two (p : ℝ[X]) (hp : p.natDegree=32) :
    Computes (inputs ℝ) 7 p := by sorry

/-- Adding any sufficiently small nonzero leading term of degree 32 suffices for cost at most six. -/
theorem degree31_ambient_border
    (q : ℝ[X]) (hq : q.natDegree=31) :
    ∃ δ : ℝ, 0<δ ∧ ∀ s : ℝ, s≠0 → |s| < δ →
      (C s*X^32+q).natDegree=32 ∧ Computes (inputs ℝ) 6 (C s*X^32+q) := by sorry

end MultiplicationBudget

namespace MultiplicationBudget.Spectra
open Polynomial

def Universal (m r : ℕ) : Prop :=
  ∀ p : ℝ[X], p.natDegree = r → Computes (inputs ℝ) m p

/-- Each degree through 28 is covered with six products. -/
theorem through_twenty_eight {r : ℕ} (hr : r ≤ 28) : Universal 6 r := by sorry

/-- Six is pointwise optimal in this range with the two stated exceptions. -/
theorem six_pointwise {r : ℕ} (hr : 19 ≤ r) (hi : r ≤ 28)
    (h20 : r ≠ 20) (h24 : r ≠ 24) (p : ℝ[X]) (hp : p.natDegree = r) :
    IsLeast {k | Computes (inputs ℝ) k p} 6 := by sorry

end MultiplicationBudget.Spectra

namespace MultiplicationBudget.FullRealClosure
open Polynomial

abbrev Ambient := Fin 65 → ℝ
def coeffs (p : ℝ[X]) : Ambient := fun i => p.coeff i

/-- Every real program with at most six multiplications, at every output degree. -/
def outputs : Set Ambient := {v | ∃ p : ℝ[X], ∃ n ≤ 6, Computes (inputs ℝ) n p ∧ v=coeffs p}

def zariskiClosure (S : Set Ambient) : Set Ambient :=
  {v | ∀ F : MvPolynomial (Fin 65) ℝ, (∀ w∈S, MvPolynomial.eval w F=0) → MvPolynomial.eval v F=0}

def coveredDegrees (S : Set Ambient) : Set ℕ :=
  {d | d≤64 ∧ ∀ p : ℝ[X], p≠0 → p.natDegree=d → coeffs p∈S}

def maxDegree (S : Set Ambient) : ℕ := sSup (coveredDegrees S)

/-- The Euclidean closure of all six-product outputs contains the subspace through degree 31. -/
theorem degree_le31_mem_euclidean (p : ℝ[X]) (hp : p.natDegree≤31) : coeffs p∈closure outputs := by sorry

/-- The real Zariski closure of all six-product outputs contains the subspace through degree 32. -/
theorem degree_le32_mem_zariski (p : ℝ[X]) (hp : p.natDegree≤32) : coeffs p∈zariskiClosure outputs := by sorry

/-- The full-output versions cannot have maximum 30 in either topology. -/
theorem real_conjecture_5_2_fails :
    maxDegree (zariskiClosure outputs)≠30 ∧ maxDegree (closure outputs)≠30 := by sorry

end MultiplicationBudget.FullRealClosure

namespace MultiplicationBudget.Upper
open Polynomial

def coefficientOutputs (r : ℕ) : Set (Fin (r+1) → ℝ) :=
  {v | ∃ p : ℝ[X], ∃ n ≤ 6, Computes (inputs ℝ) n p ∧
    p.natDegree=r ∧ ∀ i : Fin (r+1), v i = p.coeff i}

end MultiplicationBudget.Upper

namespace MultiplicationBudget
open Polynomial

/-- Every degree-r coefficient vector with nonzero leading coefficient belongs
to the closure of the exactly degree-r six-product outputs. -/
def SixDenseAt (r : ℕ) : Prop := ∀ v : Fin (r+1) → ℝ, v (Fin.last r) ≠ 0 →
  v ∈ closure (Upper.coefficientOutputs r)

noncomputable def dSix : ℕ := sSup {r | SixDenseAt r}

/-- Fixing degree 31 before taking closure prevents density. -/
theorem not_six_dense_at_thirty_one : ¬ SixDenseAt 31 := by sorry

/-- The exact-degree Euclidean maximum at six products is either 30 or 32. -/
theorem dSix_eq_thirty_or_thirty_two : dSix = 30 ∨ dSix = 32 := by sorry

end MultiplicationBudget

namespace MultiplicationBudget.RationalChart
open Polynomial

abbrev Coeff (ι : Type) := MvPolynomial ι ℚ

def evaluate {ι : Type} (u : ι → ℝ) : Coeff ι →+* ℝ :=
  (MvPolynomial.aeval u).toRingHom

@[expose] def outputs (m r : ℕ) : Set (Fin (r+1) → ℝ) :=
  {v | ∃ p : ℝ[X], ∃ n ≤ m, Computes (inputs ℝ) n p ∧
    p.natDegree = r ∧ ∀ i : Fin (r+1), v i = p.coeff i}

/-- A finite cover by lower-dimensional rational polynomial images admits one rational equation on its closure. -/
theorem finite_rational_cover_eliminates {κ:Type*} [Fintype κ] {r:ℕ}
    (counts:κ→ℕ) (small:∀ k,counts k<r+1)
    (charts:(k:κ)→Fin (r+1)→Coeff (Fin (counts k)))
    (S:Set (Fin (r+1)→ℝ))
    (covers:∀ v∈S,∃ k,∃ u:Fin (counts k)→ℝ,∀ i,v i=evaluate u (charts k i)) :
    ∃ P:Coeff (Fin (r+1)),P≠0 ∧ ∀ v∈closure S,evaluate v P=0 := by sorry

end MultiplicationBudget.RationalChart

namespace MultiplicationBudget.AlgebraicBoundary
open Polynomial

def exactOutputs (m r : ℕ) : Set (Fin (r+1) → ℝ) :=
  {v | v (Fin.last r) ≠ 0 ∧ v ∈ RationalChart.outputs m r}

def DenseAt (m r : ℕ) : Prop :=
  ∀ v : Fin (r+1) → ℝ, v (Fin.last r) ≠ 0 → v ∈ closure (exactOutputs m r)

section
/-- The real characteristic-zero instance used by the rational identity
test. Its original local name is retained so that combining the two
source modules does not merge their proof terms. -/
@[local instance 2000] theorem NoIdentity._proof_1 :
    @CharZero ℝ (@AddCommMonoidWithOne.toAddMonoidWithOne ℝ
      (@NonAssocSemiring.toAddCommMonoidWithOne ℝ
        (@Semiring.toNonAssocSemiring ℝ
          (@Ring.toSemiring ℝ (@DivisionRing.toRing ℝ Real.instDivisionRing))))) :=
  @FloorSemiring.instCharZero ℝ
    (@Ring.toSemiring ℝ (@DivisionRing.toRing ℝ Real.instDivisionRing))
    Real.partialOrder (@FloorRing.toFloorSemiring ℝ Real.instRing Real.linearOrder Real.instFloorRing)

def NoIdentity (m r : ℕ) : Prop :=
  ∀ q : MvPolynomial (Fin (r+1)) ℚ,
    (∀ v ∈ exactOutputs m r, MvPolynomial.aeval v q = 0) → q = 0

end

noncomputable def d (m : ℕ) := sSup {r | DenseAt m r}
noncomputable def D (m : ℕ) := sSup {r | NoIdentity m r}

/-- The general same-degree definition specializes to the six-product maximum. -/
theorem d_six : d 6 = dSix := by sorry

/-- Absence of a rational polynomial identity has maximum degree 32 at six products. -/
theorem D_six : D 6 = 32 := by sorry

end MultiplicationBudget.AlgebraicBoundary

namespace MultiplicationBudget.Normal
open Polynomial
variable {K : Type*} [Field K]

def spanList : List K[X] → Space K
  | [] => Submodule.span K {1}
  | b::bs => spanList bs ⊔ Submodule.span K {b}

def linearPart {A : Type*} [CommRing A] : List A[X] → List A → A[X]
  | b::bs, c::cs => c • b + linearPart bs cs
  | _, _ => 0

def factor {A : Type*} [CommRing A] (bs : List A[X]) (i : ℕ) (cs : List A) : A[X] :=
  match bs.drop (bs.length-i) with
  | [] => 1
  | b::tail => b + linearPart tail cs

inductive Compatible : List K[X] → List ℕ → Prop
  | nil : Compatible [] [0]
  | cons {bs ds} (tail : Compatible bs ds) (b : K[X]) (monic : b.Monic)
      (larger : ds.getLast?.getD 0 < b.natDegree) :
      Compatible (b :: bs) (ds ++ [b.natDegree])

/-- Affine changes with nonzero scales preserve the span after the product gate. -/
theorem normalized_product_span_eq {bs : List K[X]} {u v : K[X]} {i j : ℕ}
    (hi : i≤bs.length) (hj:j≤bs.length) (a b c d:K) (xs ys:List K)
    (hu:u=C a+b • factor bs i xs) (hv:v=C c+d • factor bs j ys)
    (hb:b≠0) (hd:d≠0) :
    spanList bs ⊔ Submodule.span K {u*v} =
      spanList (factor bs i xs*factor bs j ys::bs) := by sorry

/-- Two positive-degree operands admit normalized factors with the same update. -/
theorem normalized_positive_operands {bs:List K[X]} {u v:K[X]}
    (hu:u∈spanList bs) (hv:v∈spanList bs) (hU:0<u.natDegree) (hV:0<v.natDegree) :
    ∃ i≤bs.length,∃ j≤bs.length,∃ xs ys:List K,
      xs.length=i-1 ∧ ys.length=j-1 ∧
      spanList bs ⊔ Submodule.span K {u*v}=spanList (factor bs i xs*factor bs j ys::bs) := by sorry

/-- For an echelon list the pivot degrees are the actual operand degrees. -/
theorem normalized_echelon_gate_exact {bs:List K[X]} {ds:List ℕ}
    (hB:Compatible bs ds) {u v:K[X]}
    (hu:u∈spanList bs) (hv:v∈spanList bs) (hU:0<u.natDegree) (hV:0<v.natDegree) :
    ∃ i≤bs.length,∃ j≤bs.length,∃ xs ys:List K,
      u.natDegree=ds[i]?.getD 0 ∧ v.natDegree=ds[j]?.getD 0 ∧
      xs.length=i-1 ∧ ys.length=j-1 ∧
      (factor bs i xs).Monic ∧ (factor bs j ys).Monic ∧
      spanList bs ⊔ Submodule.span K {u*v}=spanList (factor bs i xs*factor bs j ys::bs) := by sorry

end MultiplicationBudget.Normal

namespace MultiplicationBudget.Secants
open scoped Matrix Matrix.Norms.Operator NNReal

/-- The selected operator norm is the maximum absolute row sum. -/
theorem row_norm {s : ℕ} (B : Matrix (Fin s) (Fin s) ℝ) :
    ‖B‖ = ((Finset.univ : Finset (Fin s)).sup fun i => ∑ j, ‖B i j‖₊ : ℝ≥0) := by sorry

/-- Pair-dependent secants with uniform defect below one give an inverse on the indicated closed cube. -/
theorem uniform_secant_inverse {s : ℕ} (F : (Fin s → ℝ) → (Fin s → ℝ))
    (z e : Fin s → ℝ) (B : Matrix (Fin s) (Fin s) ℝ) (hB : IsUnit B)
    {r ε η : ℝ} (hη : η < 1)
    (secant : ∀ w : Fin s → ℝ, ‖w-z‖ ≤ r → ∀ w' : Fin s → ℝ, ‖w'-z‖ ≤ r →
      ∃ J : Matrix (Fin s) (Fin s) ℝ, F w - F w' = J *ᵥ (w-w') ∧ ‖1-B*J‖ ≤ η)
    (budget : ‖B *ᵥ (F z-e)‖ + ‖B‖ * ε + η * r ≤ r)
    (y : Fin s → ℝ) (hy : ‖y-e‖ ≤ ε) :
    ∃ w : Fin s → ℝ, ‖w-z‖ ≤ r ∧ F w = y := by sorry

end MultiplicationBudget.Secants

namespace MultiplicationBudget.Dimension
open MvPolynomial

/-- A finite family of lower-dimensional real polynomial charts has a common equation on the full closure. -/
theorem finite_real_cover_eliminates {κ : Type*} [Fintype κ] {r : ℕ}
    (counts : κ → ℕ) (small : ∀ k, counts k < r+1)
    (charts : (k : κ) → Fin (r+1) → MvPolynomial (Fin (counts k)) ℝ)
    (S : Set (Fin (r+1) → ℝ))
    (covers : ∀ v ∈ S, ∃ k, ∃ u : Fin (counts k) → ℝ, ∀ i,
      v i = eval u (charts k i)) :
    ∃ P : MvPolynomial (Fin (r+1)) ℝ, P ≠ 0 ∧ ∀ v ∈ closure S, eval v P = 0 := by sorry

/-! ## The three degree-32 charts over the reals and the complex numbers -/
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

end MultiplicationBudget.Dimension

namespace MultiplicationBudget.Rank32

inductive Shape | square16 | product20 | product24 deriving DecidableEq

end MultiplicationBudget.Rank32

open MultiplicationBudget (Computes inputs)
open MultiplicationBudget.Rank32 (Shape)

namespace Book01.Chart

abbrev R33 := Fin 33 → ℝ

def circuit {K : Type*} [One K] [Add K] [Mul K] (p : Fin 34 → K) (x : K) : K :=
  let x2 := x*x
  let q4 := (x2 + p 0*x)*x2
  let q8 := (q4 + p 1*x + p 2*x2)*(q4 + p 3*x + p 4*x2)
  let q12 := (q8 + p 5*x + p 6*x2 + p 7*q4)*(q4 + p 8*x + p 9*x2)
  let q20 := (q12 + p 10*x + p 11*x2 + p 12*q4 + p 13*q8)*(q8 + p 14*x + p 15*x2 + p 16*q4)
  let q32 := (q20 + p 17*x + p 18*x2 + p 19*q4 + p 20*q8 + p 21*q12)*
     (q12 + p 22*x + p 23*x2 + p 24*q4 + p 25*q8)
  p 26 + p 27*x + p 28*x2 + p 29*q4 + p 30*q8 + p 31*q12 + p 32*q20 + p 33*q32

def point : Fin 34 → ℕ :=
  ![3,4,5,8,3,6,8,8,5,2,5,7,5,8,1,7,5,6,4,2,1,6,5,4,2,6,2,6,4,5,6,1,6,5]

def active (j : Fin 33) : Fin 34 :=
  if h : j.val < 29 then ⟨j.val,lt_trans h (by decide)⟩ else ⟨j.val+1,Nat.add_lt_add_right j.isLt 1⟩

def embed34 {R : Type*} [Zero R] (p : Fin 34 → R) : Fin 35 → R :=
  ![p 0,0,p 1,p 2,p 3,p 4,p 8,p 9,p 5,p 6,p 7,p 14,p 15,p 16,p 10,p 11,p 12,p 13,
    p 22,p 23,p 24,p 25,p 17,p 18,p 19,p 20,p 21,p 26,p 27,p 28,p 29,p 30,p 31,p 32,p 33]

end Book01.Chart

namespace Book01.Rank32
open Chart Filter Topology Polynomial

/-- All three maps use the same initial 2,4,8,12 gates and explicit real
weights. The two final gates are the actual polynomial products in each chart. -/
def wire {K : Type*} [One K] [Add K] [Mul K] (s : Shape) (p : Fin 35→K) (x : K) : K :=
  let a := x*x
  let b := (a+p 0*x)*(a+p 1*x)
  let c := (b+p 2*x+p 3*a)*(b+p 4*x+p 5*a)
  let d := (b+p 6*x+p 7*a)*(c+p 8*x+p 9*a+p 10*b)
  let pair := match s with
    | .square16 =>
      let e := (b+p 11*x+p 12*a)*(d+p 13*x+p 14*a+p 15*b+p 16*c)
      (e, (e+p 17*x+p 18*a+p 19*b+p 20*c+p 21*d)*
          (e+p 22*x+p 23*a+p 24*b+p 25*c+p 26*d))
    | .product20 =>
      let e := (c+p 11*x+p 12*a+p 13*b)*(d+p 14*x+p 15*a+p 16*b+p 17*c)
      (e, (d+p 18*x+p 19*a+p 20*b+p 21*c)*
          (e+p 22*x+p 23*a+p 24*b+p 25*c+p 26*d))
    | .product24 =>
      let e := (d+p 11*x+p 12*a+p 13*b+p 14*c)*(d+p 15*x+p 16*a+p 17*b+p 18*c)
      (e, (c+p 19*x+p 20*a+p 21*b)*
          (e+p 22*x+p 23*a+p 24*b+p 25*c+p 26*d))
  p 27 + p 28*x + p 29*a + p 30*b + p 31*c + p 32*d + p 33*pair.1 + p 34*pair.2

def origin : Fin 35→ℕ :=
  ![18,73,98,9,33,16,64,98,58,61,84,49,27,13,63,4,50,56,78,98,99,1,90,58,35,93,30,76,14,41,4,3,4,84,70]

def chosen (j : Fin 33) : Fin 35 :=
  if h : j.val<29 then ⟨j.val,lt_trans h (by decide)⟩ else ⟨j.val+2,Nat.add_lt_add_right j.isLt 2⟩

def inp (i : Fin 35) : R33 →L[ℝ] ℝ :=
  ∑ j : Fin 33, if i = chosen j then ContinuousLinearMap.proj j else 0

def weights (v : R33) (i : Fin 35) := (origin i : ℝ)+inp i v

def output (s : Shape) (v : R33) : ℝ[X] :=
  wire s (fun i=>Polynomial.C (weights v i)) X

def coordinates (s : Shape) (v : R33) (i : Fin 33) := (output s v).coeff i

/-- Each fixed real coefficient image contains a neighborhood of the displayed center. -/
theorem all_coefficient_images_open (s : Shape) : Set.range (coordinates s) ∈ 𝓝 (coordinates s 0) := by sorry

end Book01.Rank32

namespace Book01.ComplexChart
open Polynomial Rank32 Chart

abbrev Vec := Fin 33 → ℂ
abbrev Parameters := Fin 35 → ℂ
abbrev Coeff := MvPolynomial (Fin 33) ℂ

def program {R : Type*} [CommSemiring R] (s : Shape) (w : Fin 35 → R) : R[X] :=
  wire s (fun i => C (w i)) X

def coeffs {R : Type*} [CommSemiring R] (p : R[X]) (i : Fin 33) := p.coeff i.val

section
open MvPolynomial

variable {K ι σ : Type*} [Field K] [Finite ι] [Finite σ]

def points (P : ι → MvPolynomial σ K) (x : σ → K) (i : ι) : K := eval x (P i)

end

def exactImage (s : Shape) (W : Fin 35 → Coeff) : Set Vec :=
  {y | ∃ x : Vec, let p := program s (points W x)
                 p.natDegree = 32 ∧ Computes (inputs ℂ) 6 p ∧ coeffs p = y}

def ContainsPrincipal (U : Set Vec) : Prop :=
  ∃ q : Coeff, q ≠ 0 ∧ {y | MvPolynomial.eval y q ≠ 0} ⊆ U

def affineWeights {n : ℕ} (center : Fin n → ℕ) (cols : Fin 33 → Fin n) (i : Fin n) : Coeff :=
  (center i : Coeff) + ∑ j : Fin 33, if i = cols j then MvPolynomial.X j else 0

def weights35 := affineWeights origin chosen

def weights34 := affineWeights point active

def expanded := embed34 weights34

def common : Set Vec :=
  exactImage .product20 expanded ∩
    (exactImage .square16 weights35 ∩ (exactImage .product20 weights35 ∩ exactImage .product24 weights35))

/-- The four complex coefficient images with degree fixed at 32 share a nonempty principal open subset. -/
theorem common_principal : ContainsPrincipal common := by sorry

/-- The complex approximation holds with the displayed weight fixed and a common coefficient vector in the three families. -/
theorem same_degree_with_fixed_slot (p : ℂ[X]) (hp : p.natDegree = 32)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ w : Fin 34 → ℂ, w 29 = 5 ∧
      let q := Chart.circuit (Polynomial.C ∘ w) Polynomial.X
      q.natDegree = p.natDegree ∧ Computes (inputs ℂ) 6 q ∧
        dist (coeffs q) (coeffs p) < ε ∧ ∀ s, coeffs q ∈ exactImage s weights35 := by sorry

end Book01.ComplexChart
