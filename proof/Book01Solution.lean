module

public import MatrixCertificates.Degree30Result
public import MatrixCertificates.Degree31Result
public import MatrixCertificates.MultiplicationDegree
public import MatrixCertificates.Degree32EvenResult
public import MatrixCertificates.MultiplicationCubicTail
public import MatrixCertificates.Degree32SevenCost
public import MatrixCertificates.MultiplicationDegree31Border
public import Spectra.Spectrum
public import MatrixCertificates.Degree31AmbientClosure
public import MatrixCertificates.MultiplicationDichotomy
public import FiniteRationalElimination
public import MatrixCertificates.DegreeSixAlgebraic
public import NormalizedSpanEquality
public import NormalizedDegreeIdentity
public import FirstChapterResults
public import MatrixCertificates.MultiplicationRank32Open
public import ComplexChart.Common

@[expose] public section

noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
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
theorem all_coefficient_images_open (s : Shape) : Set.range (coordinates s) ∈ 𝓝 (coordinates s 0) := by
  exact MultiplicationBudget.Rank32.all_coefficient_images_open s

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
theorem common_principal : ContainsPrincipal common := by
  exact MultiplicationBudget.ComplexChart.common_principal

/-- The complex approximation holds with the displayed weight fixed and a common coefficient vector in the three families. -/
theorem same_degree_with_fixed_slot (p : ℂ[X]) (hp : p.natDegree = 32)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ w : Fin 34 → ℂ, w 29 = 5 ∧
      let q := Chart.circuit (Polynomial.C ∘ w) Polynomial.X
      q.natDegree = p.natDegree ∧ Computes (inputs ℂ) 6 q ∧
        dist (coeffs q) (coeffs p) < ε ∧ ∀ s, coeffs q ∈ exactImage s weights35 := by
  exact MultiplicationBudget.ComplexChart.same_degree_with_fixed_slot p hp ε hε

end Book01.ComplexChart

end

#print axioms MultiplicationBudget.minimal_cost_degree_thirty
#print axioms MultiplicationBudget.minimal_cost_degree_thirty_one
#print axioms MultiplicationBudget.degree_allowed_at_most_six
#print axioms MultiplicationBudget.no_degree_31_at_most_six
#print axioms MultiplicationBudget.no_degree_29_at_most_six
#print axioms MultiplicationBudget.six_products_cover_even_degree_thirty_two
#print axioms MultiplicationBudget.six_products_match_non_cubic_coefficients
#print axioms MultiplicationBudget.seven_products_cover_degree_thirty_two
#print axioms MultiplicationBudget.degree31_ambient_border
#print axioms MultiplicationBudget.Spectra.through_twenty_eight
#print axioms MultiplicationBudget.Spectra.six_pointwise
#print axioms MultiplicationBudget.FullRealClosure.degree_le31_mem_euclidean
#print axioms MultiplicationBudget.FullRealClosure.degree_le32_mem_zariski
#print axioms MultiplicationBudget.FullRealClosure.real_conjecture_5_2_fails
#print axioms MultiplicationBudget.not_six_dense_at_thirty_one
#print axioms MultiplicationBudget.dSix_eq_thirty_or_thirty_two
#print axioms MultiplicationBudget.RationalChart.finite_rational_cover_eliminates
#print axioms MultiplicationBudget.AlgebraicBoundary.d_six
#print axioms MultiplicationBudget.AlgebraicBoundary.D_six
#print axioms MultiplicationBudget.Normal.normalized_product_span_eq
#print axioms MultiplicationBudget.Normal.normalized_positive_operands
#print axioms MultiplicationBudget.Normal.normalized_echelon_gate_exact
#print axioms MultiplicationBudget.Secants.row_norm
#print axioms MultiplicationBudget.Secants.uniform_secant_inverse
#print axioms MultiplicationBudget.Dimension.finite_real_cover_eliminates
#print axioms Book01.Rank32.all_coefficient_images_open
#print axioms Book01.ComplexChart.common_principal
#print axioms Book01.ComplexChart.same_degree_with_fixed_slot
