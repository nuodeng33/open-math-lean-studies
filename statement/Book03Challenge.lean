module

public import Mathlib.Algebra.MvPolynomial.Cardinal
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.Tactic
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Ordered real fibers of chart B

Chapter 3 of *Structural Competition in Computation*, second edition,
by Minrui Xu and Zemao Wang. The coefficient map retains all 33 ordered
slots. Its rational function field degree is the complex cardinality on
a principal open. On an open cube every nearby polynomial has ten
distinct real representations. A separate weighted deformation gives
nine representations with invertible derivative, for both signs and
uniformly in a neighborhood of the labels. The cube count does not by
itself assert that all ten points are regular.

The 31-variable centered family has the same degree as the original map.
The mixed two-direction family has even degree. The generic parity
statement relates real and complex cardinalities.
The full computation of the parity of the degree from pole masses is
outside this comparison. No same-degree real density threshold is inferred.

Several source files are presented together here. The local AtLeastTwo and NeZero
proofs use the usual natural-number instance. Their names preserve the
individual Lean modules' numeral proofs under exact comparison.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4000000

namespace MultiplicationBudget
open Polynomial
variable {K : Type*} [Field K]
abbrev Space (K : Type*) [Field K] := Submodule K K[X]
inductive Computes {K : Type*} [Field K] : Space K → ℕ → K[X] → Prop where
  | finish {V p} (hp : p ∈ V) : Computes V 0 p
  | gate {V n p f g} (hf : f ∈ V) (hg : g ∈ V)
      (rest : Computes (V ⊔ Submodule.span K {f * g}) n p) : Computes V (n + 1) p
end MultiplicationBudget
namespace MultiplicationBudget
open Polynomial
noncomputable def inputs (K : Type*) [Field K] : Space K := Submodule.span K {1, X}
end MultiplicationBudget
namespace MultiplicationBudget.Chart
open Filter Topology
open scoped BigOperators
abbrev R33 := Fin 33 → ℝ
end MultiplicationBudget.Chart
namespace MultiplicationBudget.Rank32
open Chart Filter Topology
open scoped BigOperators
inductive Shape | square16 | product20 | product24 deriving DecidableEq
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
end MultiplicationBudget.Rank32
namespace MatrixCertificates.Dyadic
def scale : ℤ := 2^80
end MatrixCertificates.Dyadic
namespace MatrixCertificates.Dyadic
open scoped Matrix
abbrev V (n : ℕ) := Fin n → ℝ
end MatrixCertificates.Dyadic
namespace MultiplicationBudget.Cubic32
open MatrixCertificates.Dyadic Polynomial
noncomputable def scaled (a : ℤ) : ℝ := (a : ℝ)/(scale : ℝ)
end MultiplicationBudget.Cubic32
namespace MultiplicationBudget.BBoxes
open MatrixCertificates.Dyadic MultiplicationBudget.Cubic32
def eta : ℤ := 2^32
def target : Fin 33 → ℤ := ![0,0,0,0,0,0,-1208925819614629174706176,0,-1208925819614629174706176,0,-1208925819614629174706176,0,-1208925819614629174706176,0,-1208925819614629174706176,0,-1208925819614629174706176,0,-1208925819614629174706176,0,1208925819614629174706176,0,-1208925819614629174706176,0,-1208925819614629174706176,0,-1208925819614629174706176,0,1208925819614629174706176,0,-1208925819614629174706176,0,1208925819614629174706176]
def Near (y : V 33) := ∀ i, |scaled (target i) - y i| ≤ scaled eta
end MultiplicationBudget.BBoxes
namespace MultiplicationBudget.OrderedB
open Filter Topology Polynomial
variable {R : Type*} [CommRing R]
def lin2 (x y : R) : R[X] := C x * X + C y * X^2
def lin4 (x y a : R) : R[X] := lin2 x y + C a * X^4
end MultiplicationBudget.OrderedB
namespace MultiplicationBudget.OrderedB
open Filter Topology Polynomial Rank32 Chart
/-- All 33 input or output coordinates, with their order retained. -/
abbrev Slots (R : Type*) := Fin 33 → R
def coefficients {R : Type*} [Add R] (w : Slots R) (zero one : R) : Fin 35 → R :=
  ![w 0,zero,w 2,w 1 + one,w 3,w 1,w 7,w 8,w 4,w 5,w 6,
    w 13,w 14,w 15,w 9,w 10,w 11,w 12,w 21,w 22,w 23,w 24,
    w 16,w 17,w 18,w 19,w 20,w 25,w 26,w 27,w 28,w 29,w 30,w 31,w 32]
def program {R : Type*} [One R] [Add R] [Mul R] (w : Slots R) (zero one x : R) :=
  wire .product20 (coefficients w zero one) x
end MultiplicationBudget.OrderedB
namespace MultiplicationBudget.OrderedB
open Filter Topology Polynomial Rank32 Chart
variable {R : Type*}
/-- The polynomial obtained by the ordered six-product map. -/
def raw [CommRing R] (w : Slots R) : R[X] := program (C ∘ w) 0 1 X
end MultiplicationBudget.OrderedB
namespace MultiplicationBudget.OrderedB
open Filter Topology Polynomial
abbrev MP (n : ℕ) := MvPolynomial (Fin n) ℚ
def values {R : Type*} [CommRing R] (p : R[X]) (i : Fin 31) := p.coeff i.val
end MultiplicationBudget.OrderedB
namespace MultiplicationBudget.OrderedB
open Filter Topology Polynomial Chart
open scoped Matrix
def vec {R : Type*} [CommRing R] (p : R[X]) : Slots R := fun i => p.coeff i.val
end MultiplicationBudget.OrderedB
namespace MultiplicationBudget.OrderedB
open Filter Topology MvPolynomial IntermediateField
open scoped nonZeroDivisors
abbrev Lfield := FractionRing (MP 33)
def generators : Slots Lfield := algebraMap (MP 33) Lfield ∘ MvPolynomial.X
def family : Slots Lfield := vec (raw generators)
def Kfield : IntermediateField ℚ Lfield := IntermediateField.adjoin ℚ (Set.range family)
/-- Field degree of the ordered map at independent indeterminates. -/
def N : ℕ := Module.finrank Kfield Lfield
end MultiplicationBudget.OrderedB
namespace MultiplicationBudget.ReflectionB
open OrderedB MvPolynomial Set IntermediateField
open scoped nonZeroDivisors
variable {E : Type} [Field E] [CharZero E] {w v : Slots E}
/-- An actual tuple mapping to the specified coefficient vector. -/
def Fiber (v : Slots E) := {w : Slots E // vec (raw w) = v}
end MultiplicationBudget.ReflectionB
namespace MultiplicationBudget.ReflectionB
open OrderedB MvPolynomial
variable {E : Type} [Field E] [CharZero E] {v : Slots E}
variable (x : Slots ℝ)
abbrev up : Slots ℂ := Complex.ofRealHom ∘ x
end MultiplicationBudget.ReflectionB
namespace MultiplicationBudget.ReflectionB
open OrderedB Chart Filter Topology Polynomial Rank32
open scoped Matrix
def translated (w : Slots ℝ) (x : R33) := vec (raw (w + x))
end MultiplicationBudget.ReflectionB
namespace MultiplicationBudget.ReflectionB
open OrderedB MvPolynomial Filter Topology
def Regular (w : Slots ℝ) :=
  HasStrictFDerivAt (translated w) (fderiv ℝ (translated w) 0) 0 ∧
  (LinearMap.toMatrix' (fderiv ℝ (translated w) 0).toLinearMap).det ≠ 0
/-- Finiteness, complex degree, real parity and regularity at every real point. -/
structure Ordinary (x : Slots ℝ) : Prop where
  finite : Finite (Fiber (up x))
  count : Nat.card (Fiber (up x)) = N
  real_finite : Finite (Fiber x)
  parity : Nat.card (Fiber x) % 2 = N % 2
  nonsingular : ∀ w : Fiber x, Regular w.val
end MultiplicationBudget.ReflectionB
namespace MultiplicationBudget.TenB
open OrderedB BBoxes MatrixCertificates.Dyadic Cubic32
abbrev Idx := Fin 5 × Bool
end MultiplicationBudget.TenB
namespace MultiplicationBudget.NormalB
open Polynomial OrderedB
variable {R S : Type} [CommRing R] [CommRing S] {p : R[X]} {n : ℕ}
def series (x : Fin n → R) : R[X] := ∑ i, C (x i)*X^i.val
abbrev Labels (R : Type) := Fin 31 → R
def target (x : Labels R) := X^32 + series x
end MultiplicationBudget.NormalB
namespace MultiplicationBudget.AffineB
open Polynomial OrderedB
abbrev Labels (K : Type) := Fin 31 → K
end MultiplicationBudget.AffineB
namespace MultiplicationBudget.AffineB
open Polynomial OrderedB
variable {R S : Type} [CommRing R] [CommRing S]
@[local instance 2000] theorem seventh._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
def octic (x : Labels R) : R[X] :=
  X^8 + C (x 21)*X^6 + C (x 13)*X^5 + C (x 29)*X^3 +
  lin4 (x 14) (x 22) (x 1) + C (x 0)
def seventh (x : Labels R) :=
  x 29 + x 21*x 15 + x 13*x 23 - 2*x 21*x 13
def twelfth (x : Labels R) : R[X] :=
  X^12 + C (x 23)*X^10 + C (x 15)*X^9 + C (x 4)*X^8 +
  C (seventh x)*X^7 + C (x 24)*X^6 + C (x 16)*X^5 + C (x 30)*X^3 +
  lin4 (x 17) (x 25) (x 3) + C (x 2)
def adj (x : Labels R) := lin4 (x 18) (x 26) (x 7) + C (x 6)
def term (x : Labels R) := lin4 (x 19) (x 27) (x 9) + C (x 8)
def residual (x : Labels R) := lin4 (x 20) (x 28) (x 12) + C (x 11)
def F (x : Labels R) : R[X] :=
  twelfth x * (octic x * (twelfth x + C (x 5) * octic x + adj x) + term x) +
    C (x 10) * octic x + residual x
end MultiplicationBudget.AffineB
namespace MultiplicationBudget.AffineB
open Polynomial OrderedB
variable {R S : Type} [CommRing R] [CommRing S]
abbrev vars : Labels (MP 31) := MvPolynomial.X
def φ := values (F vars)
end MultiplicationBudget.AffineB
namespace MultiplicationBudget.Nine
open Polynomial OrderedB
abbrev Ix := Fin 31
abbrev Vec := Ix → ℝ
def weights : Fin 8 → ℕ := ![0,3,1,3,1,4,2,2]
def cost (d : ℕ) := weights ⟨d % 8, Nat.mod_lt _ (by decide)⟩
def given : Ix → ℤ :=
  ![23,186,0,0,0,0,-259276012274836892341395,-2041403803620466734099959,
    99,1162,0,0,0,0,-108606468121121486818208,-294095861724238667331749,
    74,546,0,0,0,0,-6674971415839284285603,1,17,49,0,1,0,0,22163920575830356930]
/-- The fixed integer vector of the weighted family. -/
def label : Vec := fun j => given j
def out (j : Ix) := cost (32 - j.val)
def output (s : ℝ) (y : Vec) : Vec := fun i => s ^ out i * y i
/-- The polynomial obtained by applying the output weights at scale s. -/
def curve (s : ℝ) (y : Vec) := NormalB.target (output s y)
/-- Invertibility of the derivative on the full 33 coordinates. -/
def RawRegular (w : Slots ℝ) : Prop :=
  (fderiv ℝ (fun g : Slots ℝ => vec (raw g)) w).IsInvertible
end MultiplicationBudget.Nine
namespace MultiplicationBudget.StagesB
open Polynomial OrderedB AffineB
def color (i : Fin 31) : ℕ :=
  if i.val < 13 then 0 else if i.val < 21 then 1 else if i.val < 29 then 2 else 3
abbrev Level := Fin 31 → ℕ
def src₁ : Level := fun i => color i
def src₂ : Level := fun i => color i / 2
def dst₁ : Level := fun j => j.val
def dst₂ : Level := fun j => j.val / 2
end MultiplicationBudget.StagesB
namespace MultiplicationBudget.StagesB
open Polynomial OrderedB AffineB
variable {R : Type} [CommRing R] (x : Labels R)
def lift (c : Level) (x : Labels R) : Labels R[X] := fun i => C (x i) * X^(c i%2)
def rawOne (j : Fin 31) : R[X] := (F (lift src₁ x)).coeff j.val
def G₀ : Labels R := fun j => (rawOne x j).coeff (dst₁ j % 2)
def H : Labels R := fun j => (G₀ (lift src₂ x) j).coeff (dst₂ j % 2)
end MultiplicationBudget.StagesB
namespace MF25.BGenericSquare
open MultiplicationBudget OrderedB AffineB
variable {m : ℕ}
abbrev P (m : ℕ) := MvPolynomial (Fin m) ℚ
abbrev L (m : ℕ) := FractionRing (P m)
def labels (f : Fin m → P m) := algebraMap (P m) (L m) ∘ f
def K (f : Fin m → P m) := IntermediateField.adjoin ℚ (Set.range (labels f))
end MF25.BGenericSquare
namespace MF25.BGenericSquare
open MultiplicationBudget
/-- The polynomial family on the 31 centered coordinates. -/
def originalFpoly : Fin 31 → P 31 := AffineB.φ
end MF25.BGenericSquare
namespace MF25.BQuarterTwist
open MultiplicationBudget BGenericSquare
/-- The mixed 31-coordinate family obtained by extracting the two parity blocks in succession. -/
def actualHFamily : Fin 31 → P 31 := StagesB.H MvPolynomial.X
end MF25.BQuarterTwist
namespace MultiplicationBudget.Book03
open OrderedB Nine
@[local instance 2000] theorem fourth._proof_1 : @NeZero Nat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0))) (32 + 1) := Nat.instNeZeroSucc
/-- Fourth recovered coordinate, written directly in the 33 ordered slots. The Solution proves equality with the original decoder by reflexivity. -/
def fourth (g : Slots ℝ) : ℝ :=
  g 8 * (g 2 * g 3) + g 7 * (g 1 * (g 2 + g 3) + g 3) +
    g 8 * g 5 + g 24 * ((g 1 + 1) * g 1) + g 23
end MultiplicationBudget.Book03

/-! ## Compared statements -/
namespace MultiplicationBudget.OrderedB
open Filter Topology Polynomial Rank32 Chart
variable {R : Type*}
/-- The ordered formula uses at most six products and has degree at most 32. -/
theorem raw_budget (w : Slots ℝ) : Computes (inputs ℝ) 6 (raw w) ∧ (raw w).natDegree ≤ 32 := by sorry
end MultiplicationBudget.OrderedB
namespace MultiplicationBudget.OrderedB
open Filter Topology MvPolynomial IntermediateField
open scoped nonZeroDivisors
/-- All 33 output coordinates of the original ordered family are algebraically independent over the rationals. -/
theorem family_independent : AlgebraicIndependent ℚ family := by sorry
/-- The extension over the field of the 33 output coordinates is finite. -/
theorem degree_finite : FiniteDimensional Kfield Lfield := by sorry
/-- The ordered degree is strictly positive. -/
theorem degree_positive : 0 < N := by sorry
end MultiplicationBudget.OrderedB
namespace MultiplicationBudget.ReflectionB
open OrderedB MvPolynomial Filter
/-- For complex labels on a principal open, the fiber is finite with cardinality the ordered degree. -/
theorem generic_degree :
    ∃ p : MP 33, p ≠ 0 ∧ ∀ y : Slots ℂ, aeval y p ≠ 0 →
      Finite (Fiber y) ∧ Nat.card (Fiber y) = N := by sorry
end MultiplicationBudget.ReflectionB
namespace MultiplicationBudget.ReflectionB
open OrderedB MvPolynomial Filter Topology
/-- One dense principal open of real labels gives the complex count, real finiteness, matching parity and nonsingularity simultaneously. -/
theorem ordinary_generic :
    ∃ p : MP 33, p ≠ 0 ∧ IsOpen {x : Slots ℝ | aeval x p ≠ 0} ∧
      Dense {x : Slots ℝ | aeval x p ≠ 0} ∧
      ∀ x : Slots ℝ, aeval x p ≠ 0 → Ordinary x := by sorry
end MultiplicationBudget.ReflectionB
namespace MultiplicationBudget.TenB
open OrderedB BBoxes ReflectionB
/-- A nonempty open subset consists of ordinary targets with at least ten real preimages. -/
theorem ordinary_ten : ∃ U : Set (Slots ℝ), IsOpen U ∧ U.Nonempty ∧
      ∀ y ∈ U, Near y ∧ Ordinary y ∧ 10 ≤ Nat.card (Fiber y) := by sorry
end MultiplicationBudget.TenB
namespace MultiplicationBudget.TenB
open OrderedB BBoxes Polynomial MatrixCertificates.Dyadic Cubic32
/-- A full coefficient cube of radius two to the power minus 48 has at least ten distinct ordered real representations per target. -/
theorem published_ordered_fibers :
    10 ≤ N ∧
    ∃ y : ℝ[X], y.Monic ∧ y.natDegree = 32 ∧ y.comp (-X) = y ∧
      ∀ z : ℝ[X], z.natDegree ≤ 32 →
        ‖vec z - vec y‖ < (2^48 : ℝ)⁻¹ →
        ∃ g : Idx → Slots ℝ, Function.Injective g ∧ ∀ i, raw (g i) = z := by sorry
end MultiplicationBudget.TenB
namespace MultiplicationBudget.Nine
open Polynomial OrderedB
/-- Along the stated weighted family of labels there are nine distinct ordered regular real preimages for all sufficiently small nonzero scales. -/
theorem original_nine_real :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, 0 < |s| → |s| < ε →
      ∃ g : Fin 9 → Slots ℝ, Function.Injective g ∧
        ∀ i, raw (g i) = curve s label ∧ RawRegular (g i) := by sorry
end MultiplicationBudget.Nine
namespace MF25.BGenericSquare
open MultiplicationBudget
/-- The centered 31-variable polynomial coordinates are algebraically independent. -/
theorem originalF_independent : AlgebraicIndependent ℚ originalFpoly := by sorry
/-- Centering preserves the degree of the ordered map. -/
theorem originalF_degree_eq_N : Module.finrank (K originalFpoly) (L 31) = OrderedB.N := by sorry
end MF25.BGenericSquare
namespace MF25.BQuarterTwist
open MultiplicationBudget BGenericSquare
/-- The two-direction mixed family has 31 algebraically independent coordinates. -/
theorem actualH_independent : AlgebraicIndependent ℚ actualHFamily := by sorry
/-- The function-field extension of that mixed family is finite. -/
theorem actualH_finite : Module.Finite (K actualHFamily) (L 31) := by sorry
/-- The mixed-family degree is positive, so its evenness is not a convention for infinite extensions. -/
theorem actualH_degree_positive : 0 < Module.finrank (K actualHFamily) (L 31) := by sorry
end MF25.BQuarterTwist
namespace MultiplicationBudget.PencilTwist
open StagesB MF25.BGenericSquare
variable {I E : Type} [Field E] [CharZero E]
/-- The degree of the mixed two-direction family H is even. This statement concerns the mixed family only. -/
theorem d00_even : Even (Module.finrank (K MF25.BQuarterTwist.actualHFamily) (L 31)) := by sorry
end MultiplicationBudget.PencilTwist
namespace MultiplicationBudget.Book03
open OrderedB Nine
/-- With one positive tolerance for both signs and all nearby labels, nine distinct ordered regular preimages have strictly ordered recovered fourth slots. -/
theorem ordered_nine_nearby_labels :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, s ≠ 0 → |s| < ε → ∀ y : Vec, ‖y - Nine.label‖ < ε →
      ∃ g : Fin 9 → Slots ℝ, Function.Injective g ∧ StrictMono (fun i => fourth (g i)) ∧
        ∀ i, raw (g i) = curve s y ∧ RawRegular (g i) := by sorry
end MultiplicationBudget.Book03
