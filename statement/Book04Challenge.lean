module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Tactic
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Two pair closures and a single-target comparison

Chapter 4 of *Structural Competition in Computation*, second edition,
by Minrui Xu and Zemao Wang. The pair tests retain the degree bounds on
each representative before taking the Euclidean closure. They use an
inverse series for B and a specified square root for C. The B residual
controls the distance uniformly on compact sets of the centered monic
slice. No exponent larger than one half works in general.

The distance comparison uses the same target for all three histories
before taking the maximum. The zero-error criterion does not assert that
the error actually vanishes. Topological filling obstructions and the
ordered-degree parity proof are not selected here.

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
namespace MultiplicationBudget.ABCCommon
open Polynomial
@[local instance 2000] theorem residue._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
def addRow (V : Space ℝ) (p : ℝ[X]) : Space ℝ := V ⊔ Submodule.span ℝ {p}
/-- Adjoin one product of two available polynomials at each step, starting from 1 and X. -/
inductive Grow : ℕ → Space ℝ → Prop where
  | start : Grow 0 (inputs ℝ)
  | step {n : ℕ} {V : Space ℝ} {f g : ℝ[X]} (h : Grow n V)
      (hf : f ∈ V) (hg : g ∈ V) : Grow (n+1) (addRow V (f*g))
/-- Both polynomials occur in a common space after five products. -/
def Pair (M D : ℝ[X]) := ∃ V, Grow 5 V ∧ M ∈ V ∧ D ∈ V
/-- The two readouts share five products, with both operands of the fifth product of degree twelve. -/
def Pair12 (P D : ℝ[X]) := ∃ V, Grow 4 V ∧ ∃ f ∈ V, ∃ g ∈ V,
  f.natDegree = 12 ∧ g.natDegree = 12 ∧ P ∈ addRow V (f*g) ∧ D ∈ addRow V (f*g)
def vec (m : ℕ) (p : ℝ[X]) : Fin (m+1) → ℝ := fun i => p.coeff i.val
/-- Both degree restrictions are imposed before forming the set of output vectors. -/
def joint (m n : ℕ) (P : ℝ[X] → ℝ[X] → Prop) :
    Set ((Fin (m+1) → ℝ) × (Fin (n+1) → ℝ)) :=
  {z | ∃ f g : ℝ[X], P f g ∧ f.natDegree ≤ m ∧ g.natDegree ≤ n ∧ z = (vec m f,vec n g)}
def E : Space ℝ := addRow (addRow (inputs ℝ) (X^2)) (X^4)
def quart (d e : ℝ) := X^4+C d*X^2+C e*X
def residue (H : ℝ[X]) (d e : ℝ) :=
  H.coeff 3 - d*H.coeff 5 - e*H.coeff 6 + 2*d*e
end MultiplicationBudget.ABCCommon
namespace MultiplicationBudget.ABCCommon
open Polynomial
@[local instance 2000] theorem L._proof_1 : @NeZero Nat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0))) (7 + 1) := Nat.instNeZeroSucc
@[local instance 2000] theorem operand._proof_1 : @NeZero Nat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0))) (3 + 1) := Nat.instNeZeroSucc
@[local instance 2000] theorem q._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
abbrev Base := Fin 8 → ℝ
def L (p : Base) := quart (p 0) (p 1)
def Lp (p : Base) := L p + C (p 2)*X^2 + C (p 3)*X
def H (p : Base) := L p * Lp p + C (p 4)*X^3
def Ω (p : Base) := C (p 5)*(L p*X^2) + C (p 6)*(L p*X) + C (p 7)*X^3
def T (p : Base) := H p * L p - Ω p
def U (p : Base) := addRow E (H p)
def V (p : Base) := addRow (U p) (T p)
def q (p : Base) (x : Fin 4 → ℝ) : Fin 6 → ℝ :=
  ![x 0^2, 2*x 0*x 2, 2*x 0*x 3,
    2*x 1*x 2-p 2*x 1^2+2*x 0*x 1*p 5,
    2*x 1*x 3-p 3*x 1^2+2*x 0*x 1*p 6,
    2*x 2*x 3-p 4*x 1^2+2*x 0*x 1*p 7]
def ρ (p : Base) := p 4*p 5 - (p 0+p 2)*p 7
def Z (p : Base) : Fin 6 → ℝ := ![1,-p 5,-p 6,0,ρ p,-p 0*ρ p]
end MultiplicationBudget.ABCCommon
namespace MultiplicationBudget.PairB
open Polynomial ABCCommon Filter Topology Set
@[local instance 2000] theorem x._proof_2 : @NeZero Nat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0))) (7 + 1) := Nat.instNeZeroSucc
@[local instance 2000] theorem first._proof_1 : @NeZero Nat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0))) (5 + 1) := Nat.instNeZeroSucc
@[local instance 2000] theorem x._proof_1 : @NeZero Nat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0))) (3 + 1) := Nat.instNeZeroSucc
@[local instance 2000] theorem atPole._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
abbrev Four := Fin 4 → ℝ
abbrev Six := Fin 6 → ℝ
abbrev Triple := Fin 3 → ℝ
abbrev Data := Base × Four × Six
def x (z : Data) : Triple :=
  ![z.2.1 0+z.1 5,z.2.1 1+z.1 6,z.2.1 2+z.1 7]
def n (z : Data) (b : ℝ) : Six := z.2.2 - b • Z z.1
def c (z : Data) (b : ℝ) := z.2.1 0+b*z.1 2
def f (z : Data) (b : ℝ) := z.2.1 1+b*z.1 3
def first (z : Data) (b : ℝ) : ℝ := n z b 0
def second (z : Data) (b : ℝ) := n z b 1 - first z b*c z b
def third (z : Data) (b : ℝ) := n z b 2 - first z b*f z b
def y (z : Data) (b : ℝ) : Triple :=
  ![n z b 3-b*second z b-first z b*b*z.1 5,
    n z b 4-b*third z b-first z b*b*z.1 6,
    n z b 5-c z b*third z b-f z b*second z b-first z b*b*z.1 7]
def atPole (p : Base) : Triple := ![p 2,p 3,2*p 2*p 3]
def parallel (v w : Triple) := ∀ i j, v i * w j = v j * w i
def linear (z : Data) (b : ℝ) := z.2.1 2 = -z.1 4*b ∧ z.2.1 3 = -z.1 7*b
def finiteTrial (z : Data) (b : ℝ) := linear z b ∧ parallel (x z) (y z b)
def infiniteTrial (z : Data) := z.1 4 = 0 ∧ z.1 7 = 0 ∧ parallel (x z) (atPole z.1)
/-- The B test includes both finite and unbounded parameter sequences. -/
def criterion (z : Data) := (∃ b, finiteTrial z b) ∨ infiniteTrial z
end MultiplicationBudget.PairB
namespace MultiplicationBudget.PairB
open Polynomial ABCCommon Filter Topology Set
@[local instance 2000] theorem tc._proof_2 : @NeZero Nat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0))) (7 + 1) := Nat.instNeZeroSucc
@[local instance 2000] theorem ta._proof_1 : @NeZero Nat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0))) (5 + 1) := Nat.instNeZeroSucc
@[local instance 2000] theorem tc._proof_1 : @NeZero Nat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0))) (3 + 1) := Nat.instNeZeroSucc
def ta (z : Data) (p q : ℝ) := q*z.2.2 0-p
def tc (z : Data) (p q : ℝ) := q*z.2.1 0+p*z.1 2
def tf (z : Data) (p q : ℝ) := q*z.2.1 1+p*z.1 3
def tC (z : Data) (p q : ℝ) :=
  q^2*z.2.2 1 + p*q*z.1 5 - ta z p q * tc z p q
def tJ (z : Data) (p q : ℝ) :=
  q^2*z.2.2 2 + p*q*z.1 6 - ta z p q * tf z p q
def hom (z : Data) (p q : ℝ) : Triple :=
  ![-q^3*z.2.2 3 + p*tC z p q + p*q*ta z p q*z.1 5,
    -q^3*z.2.2 4 + p*q^2*ρ z.1 + p*tJ z p q + p*q*ta z p q*z.1 6,
    -q^3*z.2.2 5 - p*q^2*z.1 0*ρ z.1 + tc z p q*tJ z p q +
      tf z p q*tC z p q + p*q*ta z p q*z.1 7]
end MultiplicationBudget.PairB
namespace MultiplicationBudget.PairB
open Polynomial ABCCommon Filter Topology Set
def circle : Set (ℝ × ℝ) := {u | u.1^2+u.2^2 = 1}
end MultiplicationBudget.PairB
namespace MultiplicationBudget.MeanPair
open Polynomial
structure Top (n : ℕ) (p : ℝ[X]) : Prop where
  cap : p.natDegree ≤ n
  coeff : p.coeff n = 1
structure Centered (n : ℕ) (p : ℝ[X]) : Prop extends Top n p where
  center : p.coeff (n-1) = 0
end MultiplicationBudget.MeanPair
namespace MultiplicationBudget.MeanPair
open Polynomial
variable {m n k i : ℕ} {M D S T L A U V p q : ℝ[X]}
def adjust (n i : ℕ) (p q A : ℝ[X]) :=
  A + C ((p-q*A).coeff (n+i)) * X^i
def quotient (n : ℕ) (p q : ℝ[X]) :=
  adjust n 0 p q (adjust n 1 p q (adjust n 2 p q (adjust n 3 p q (X^4))))
end MultiplicationBudget.MeanPair
namespace MultiplicationBudget.MeanPair
open Polynomial
def resR (M D : ℝ[X]) := (M-D*quotient 12 M D).coeff 11
end MultiplicationBudget.MeanPair
namespace MultiplicationBudget.MeanPair
open Polynomial
variable {m n k i : ℕ} {M D S T L A U V p q : ℝ[X]}
def correct (p : ℝ[X]) (i : ℕ) (a : ℝ) := p-C a*X^i
end MultiplicationBudget.MeanPair
namespace MultiplicationBudget.Rank32
open Filter Topology
open scoped BigOperators
@[local instance 2000] theorem wire._proof_1 : @NeZero Nat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0))) (34 + 1) := Nat.instNeZeroSucc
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
namespace MultiplicationBudget.MeanPair
open Polynomial ABCCommon
def stem (u v w : ℝ) : ℝ[X] := X^8 + C u*X^6 + C v*X^5 + C w*X^3
end MultiplicationBudget.MeanPair
namespace MultiplicationBudget.MeanPair
open Polynomial ABCCommon
@[local instance 2000] theorem recover._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
structure Recipe where
  u : ℝ
  v : ℝ
  w : ℝ
  d : ℝ
  e : ℝ
  z : ℝ
def pivot (D r : ℝ[X]) (a b : ℝ) :=
  r.coeff 7-(D.coeff 10-a)*r.coeff 9-(D.coeff 9-b)*r.coeff 10
def recover (D r : ℝ[X]) (a b : ℝ) : Recipe :=
  let z := 2*r.coeff 10*r.coeff 9/pivot D r a b
  let u := D.coeff 10-a+r.coeff 10/z
  let v := D.coeff 9-b+r.coeff 9/z
  let d := D.coeff 10-u
  let e := D.coeff 9-v
  ⟨u,v,D.coeff 7-u*e-v*d,d,e,z⟩
def Recipe.oct (x : Recipe) := stem x.u x.v x.w
def OpenRows (D r : ℝ[X]) (a b : ℝ) :=
  r.coeff 10 ≠ 0 ∧ r.coeff 9 ≠ 0 ∧ pivot D r a b ≠ 0
def Guard (D r : ℝ[X]) (a b : ℝ) :=
  let t := recover D r a b
  OpenRows D r a b ∧ residue t.oct t.d t.e ≠ 0 ∧ residue t.oct a b ≠ 0
end MultiplicationBudget.MeanPair
namespace MultiplicationBudget.MeanPair
open Polynomial ABCCommon Topology Filter Metric Set
abbrev Row (n : ℕ) := Fin (n+1) → ℝ
def rebuild (n : ℕ) (x : Row n) := ∑ i : Fin (n+1), C (x i) * X^i.val
end MultiplicationBudget.MeanPair
namespace MultiplicationBudget.ABCCommon
open Polynomial
variable {P Q D F G M N H T f g p q x y w : ℝ[X]} {n m j k : ℕ} {V W : Space ℝ} {a b c d e : ℝ}
def Via (V : Space ℝ) (m n : ℕ) (W : Space ℝ) : Prop :=
  ∃ f ∈ V, ∃ g ∈ V, f.Monic ∧ g.Monic ∧ f.natDegree = m ∧ g.natDegree = n ∧
    W = addRow V (f*g)
end MultiplicationBudget.ABCCommon
namespace MultiplicationBudget.ABCCommon
open Polynomial
variable {α : Type*} [TopologicalSpace α] {f : α → ℝ[X]} {t : α → ℝ} {n : ℕ} {p : ℝ[X]}
def fromVec (n : ℕ) (v : Fin (n+1) → ℝ) := ∑ i : Fin (n+1), C (v i)*X^i.val
end MultiplicationBudget.ABCCommon
namespace MultiplicationBudget.ABCCommon
open Polynomial
abbrev Full := Fin 16 → ℝ
def col (p : Base) : Fin 16 → ℝ[X] :=
  ![1,X,X^2,X^3,X^4,L p*X,L p*X^2,X^7,H p,H p*X,H p*X^2,H p*X^3,
    T p,T p*X,T p*X^2,H p^2]
def exponent (i : Fin 16) := if i.val = 15 then 16 else i.val
end MultiplicationBudget.ABCCommon
namespace MultiplicationBudget.ABCCommon
open Polynomial Matrix
def matrix (p : Base) : Matrix (Fin 16) (Fin 16) ℝ :=
  Matrix.of fun i j => (col p j).coeff (exponent i)
def observe (Y : ℝ[X]) : Full := fun i => Y.coeff (exponent i)
def readAll (p : Base) (Y : ℝ[X]) : Full := (matrix p)⁻¹ *ᵥ observe Y
end MultiplicationBudget.ABCCommon
namespace MultiplicationBudget.ABCCommon
open Polynomial
@[local instance 2000] theorem principal._proof_1 : @NeZero Nat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0))) (15 + 1) := Nat.instNeZeroSucc
abbrev MainRows := (Fin 4 → ℝ) × (Fin 6 → ℝ)
def principal (w : Full) : MainRows :=
  (![w 14,w 13,w 11,w 7],![w 15,w 10,w 9,w 6,w 5,w 3])
def restoreRows (p : Base) (Y : ℝ[X]) := principal (readAll p Y)
end MultiplicationBudget.ABCCommon
namespace MultiplicationBudget.PairPrefix
open Filter Topology Set ABCCommon Polynomial
structure Head (n : ℕ) (F : ℝ[X]) : Prop where
  monic : F.Monic
  degree : F.natDegree = n
  center : F.coeff (n-1) = 0
end MultiplicationBudget.PairPrefix
namespace MultiplicationBudget.PairPrefix
open Filter Topology Set ABCCommon Polynomial
variable {p : Base} {P G D F H₀ L₀ f g h v : ℝ[X]} {A W Y : Space ℝ} {m n k : ℕ} {b c d e : ℝ}
@[local instance 2000] theorem data._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
def data (F : ℝ[X]) (d e w x y : ℝ) : Base :=
  ![d,e,F.coeff 6-2*d,F.coeff 5-2*e,residue F d e,w,x,y]
end MultiplicationBudget.PairPrefix
namespace MultiplicationBudget.PairPrefix
open Filter Topology Set ABCCommon Polynomial
variable {p : Base} {P G D F H₀ L₀ f g h v : ℝ[X]} {A W Y : Space ℝ} {m n k : ℕ} {b c d e : ℝ}
def unit (n : ℕ) (P : ℝ[X]) := (P.coeff n)⁻¹ • P
def drift (n : ℕ) (P : ℝ[X]) := -((P.coeff n)⁻¹*P.coeff (n-1) / n)
def normal (n : ℕ) (P : ℝ[X]) := taylor (drift n P) (unit n P)
end MultiplicationBudget.PairPrefix
namespace MultiplicationBudget.PairPrefix
open Filter Topology Set ABCCommon Polynomial
abbrev Coeff (n : ℕ) := Fin (n+1) → ℝ
end MultiplicationBudget.PairPrefix
namespace MultiplicationBudget.PairBReal
open Filter Topology Set ABCCommon Polynomial PairB PairPrefix
abbrev Ordinary := Coeff 20 × Coeff 12
def core (p : Base) := T p*H p
end MultiplicationBudget.PairBReal
namespace MultiplicationBudget.PairBReal
open Filter Topology Set ABCCommon Polynomial PairB PairPrefix
variable {p : Base} {u v : Four} {y : Data} {f g G D : ℝ[X]} {a b c d e h j k : ℝ}
@[local instance 2000] theorem quartD._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
def drop5 (f : ℝ[X]) (n : ℕ) := f.coeff (n-5)-f.coeff (n-2)*f.coeff (n-3)
def quartD (G D : ℝ[X]) := 2*D.coeff 10-G.coeff 18
def quartE (G D : ℝ[X]) := 2*D.coeff 9-G.coeff 17
end MultiplicationBudget.PairBReal
namespace MultiplicationBudget.PairBReal
open Filter Topology Set ABCCommon Polynomial PairB PairPrefix
variable {p : Base} {u v : Four} {y : Data} {f g G D : ℝ[X]} {a b c d e h j k : ℝ}
@[local instance 2000] theorem enter._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
def oct6 (G D : ℝ[X]) := G.coeff 18-D.coeff 10
def oct5 (G D : ℝ[X]) := G.coeff 17-D.coeff 9
def oct3 (G D : ℝ[X]) := drop5 G 20-drop5 D 12+oct6 G D*oct5 G D
def enter (a b c d e w x y : ℝ) : Base :=
  ![a,b,c-2*a,d-2*b,e-a*d-b*c+2*a*b,w,x,y]
def pivot (G D : ℝ[X]) (w x y : ℝ) : Base :=
  enter (quartD G D) (quartE G D) (oct6 G D) (oct5 G D) (oct3 G D) w x y
end MultiplicationBudget.PairBReal
namespace MultiplicationBudget.PairBReal
open Filter Topology Set ABCCommon Polynomial PairB PairPrefix
variable {p : Base} {u v : Four} {y : Data} {f g G D : ℝ[X]} {a b c d e h j k : ℝ}
def row (g f : ℝ[X]) (i : ℕ) := f.coeff 8*g.coeff i-f.coeff i
def small (D : ℝ[X]) (p : Base) := D-H p*L p
def slot (G D : ℝ[X]) (i : ℕ) :=
  let p := pivot G D 0 0 0
  row (H p) (small D p) i
def solveBase (G D : ℝ[X]) :=
  pivot G D (slot G D 6) (slot G D 5)
    (slot G D 3 - quartE G D*slot G D 6 - quartD G D*slot G D 5)
def recover (G D : ℝ[X]) : Data :=
  let p := solveBase G D
  (p,restoreRows p (G-core p))
end MultiplicationBudget.PairBReal
namespace MultiplicationBudget.MeanPair
open Polynomial
abbrev PS := PowerSeries ℝ
end MultiplicationBudget.MeanPair
namespace MultiplicationBudget.MeanPair
open Polynomial
variable {m n k i : ℕ} {M D S T L A U V p q : ℝ[X]}
def reverseAt (n : ℕ) (p : ℝ[X]) : PS := (reflect n p : ℝ[X])
end MultiplicationBudget.MeanPair
namespace MultiplicationBudget.PairLaurent
open Filter Topology Set Polynomial
open MeanPair
variable {u v : PS} {m n : ℕ} {G D P : ℝ[X]}
def Root24 (P : ℝ[X]) (u : PS) : Prop :=
  PowerSeries.constantCoeff u = 1 ∧ u^2 = reverseAt 24 P
end MultiplicationBudget.PairLaurent
namespace MultiplicationBudget.PairLaurent
open Filter Topology Set Polynomial
open MeanPair
variable {u v : PS} {m n : ℕ} {G D P : ℝ[X]}
@[local instance 2000] theorem errorB._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
def drop5 (F : ℝ[X]) (n : ℕ) := F.coeff (n-5)-F.coeff (n-2)*F.coeff (n-3)
def errorB (G D : ℝ[X]) := 2*drop5 D 12-drop5 G 20+
  (2*D.coeff 10-G.coeff 18)*(2*D.coeff 9-G.coeff 17)
def corrected (G D : ℝ[X]) := G+C (errorB G D)*X^15
end MultiplicationBudget.PairLaurent
namespace MultiplicationBudget.PairC
open Filter Topology Set ABCCommon
@[local instance 2000] theorem Parallel._proof_1 : @NeZero Nat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0))) (7 + 1) := Nat.instNeZeroSucc
@[local instance 2000] theorem Axis._proof_1 : @NeZero Nat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0))) (5 + 1) := Nat.instNeZeroSucc
@[local instance 2000] theorem Parallel._proof_2 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
abbrev Four := Fin 4 → ℝ
abbrev Six := Fin 6 → ℝ
def Square (p : Base) (K : Six) : Prop := ∃ x, q p x = K
def Axis (K : Six) : Prop :=
  K 0 = 0 ∧ ((K 2 = 0 ∧ K 4 = 0) ∨ (K 1 = 0 ∧ K 3 = 0))
def Parallel (p : Base) (K : Six) : Prop :=
  p 4 = p 2 * p 3 / 2 ∧ (p 2 ≠ 0 ∨ p 3 ≠ 0) ∧ K 0 = 0 ∧
  ∃ l : ℝ, K 1 = l*p 2 ∧ K 2 = l*p 3
def Singular (p : Base) (K : Six) : Prop :=
  p 4 = 0 ∧ p 2 = 0 ∧ p 3 = 0 ∧ 0 ≤ K 0
def Test (p : Base) (K : Six) : Prop :=
  Square p K ∨ Axis K ∨ Parallel p K ∨ Singular p K
end MultiplicationBudget.PairC
namespace MultiplicationBudget.PairC
open Filter Topology Set ABCCommon
@[local instance 2000] theorem sums._proof_2 : @NeZero Nat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0))) (7 + 1) := Nat.instNeZeroSucc
@[local instance 2000] theorem sums._proof_1 : @NeZero Nat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0))) (4 + 1) := Nat.instNeZeroSucc
@[local instance 2000] theorem trial._proof_1 : Nat.AtLeastTwo (3 + 1) := Nat.instAtLeastTwoHAddOfNat 3
abbrev Aux := Fin 5 → ℝ
abbrev Data := Base × Aux × Six
def sums (p : Base) (a : Aux) (b : ℝ) : Four :=
  ![a 0,b,a 1+b*p 2,a 2+b*p 3]
def trial (p : Base) (a : Aux) (N : Six) (b : ℝ) : Six :=
  q p (sums p a b) - (4:ℝ) • (N - b • Z p)
def Cross (y : Data) (b : ℝ) : Prop :=
  y.2.1 3 = -y.1 4*b ∧ y.2.1 4 = -y.1 7*b
def finiteTrial (y : Data) (b : ℝ) : Prop :=
  Cross y b ∧ Test y.1 (trial y.1 y.2.1 y.2.2 b)
def atInfinity (y : Data) : Prop := y.1 4 = 0 ∧ y.1 7 = 0 ∧ y.1 2 = 0 ∧ y.1 3 = 0
/-- Either a finite trial succeeds or all four displayed base coordinates vanish. -/
def criterion (y : Data) : Prop := (∃ b, finiteTrial y b) ∨ atInfinity y
def raw : Set Data :=
  {y | ∃ b, Cross y b ∧ Square y.1 (trial y.1 y.2.1 y.2.2 b)}
def regular : Set Data := {y | y ∈ raw ∧ y.1 4 ≠ 0}
end MultiplicationBudget.PairC
namespace MultiplicationBudget.PairC
open Filter Topology Set ABCCommon
@[local instance 2000] theorem tailGraph._proof_1 : @NeZero Nat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0))) (7 + 1) := Nat.instNeZeroSucc
def tailGraph : Set (Data × ℝ) :=
  {z | ∃ b : ℝ, 0 < b ∧ z.2 = b⁻¹ ∧ z.1.1 4 ≠ 0 ∧ Cross z.1 b ∧
    Square z.1.1 (trial z.1.1 z.1.2.1 z.1.2.2 b)}
end MultiplicationBudget.PairC
namespace MultiplicationBudget.PairCReal
open Filter Topology Set ABCCommon Polynomial PairC PairPrefix
def core (p : Base) (j : ℝ) := T p^2 + C j*(T p*H p)
end MultiplicationBudget.PairCReal
namespace MultiplicationBudget.PairCReal
open Filter Topology Set ABCCommon Polynomial PairC PairPrefix
@[local instance 2000] theorem assign._proof_1 : @NeZero Nat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0))) (3 + 1) := Nat.instNeZeroSucc
@[local instance 2000] theorem quartD._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
def quartD (P D : ℝ[X]) := P.coeff 22 / 2 - D.coeff 6
def quartE (P D : ℝ[X]) := P.coeff 21 / 2 - D.coeff 5
def drop5 (P : ℝ[X]) (n : ℕ) := P.coeff (n-5) - P.coeff (n-2)*P.coeff (n-3)
def HeadOK (P D : ℝ[X]) :=
  drop5 P 24 / 2 - drop5 D 8 = -quartD P D * quartE P D
def baseZero (P D : ℝ[X]) := data D (quartD P D) (quartE P D) 0 0 0
def jo (P D : ℝ[X]) :=
  P.coeff 20 - ((T (baseZero P D)).coeff 10)^2 - 2*(T (baseZero P D)).coeff 8
def initial (P D : ℝ[X]) := P - core (baseZero P D) (jo P D)
def omegaOne (F : ℝ[X]) := -F.coeff 18/2
def omegaTwo (F : ℝ[X]) := -F.coeff 17/2
def omegaThree (F B : ℝ[X]) :=
  -F.coeff 15/2 - omegaOne F*B.coeff 13 - omegaTwo F*B.coeff 14
def solveBase (P D : ℝ[X]) :=
  let z := baseZero P D
  let F := initial P D
  data D (quartD P D) (quartE P D) (omegaOne F) (omegaTwo F) (omegaThree F (T z*L z))
def normalizedResidual (P D : ℝ[X]) := P - core (solveBase P D) (jo P D)
def assign (p : Base) (j : ℝ) (m : MainRows) : Data :=
  (p,![j,m.1 0,m.1 1,m.1 2,m.1 3],m.2)
def recover (P D : ℝ[X]) : Data :=
  assign (solveBase P D) (jo P D) (restoreRows (solveBase P D) (normalizedResidual P D))
end MultiplicationBudget.PairCReal
namespace MultiplicationBudget.BCScalar
open Filter Topology Set ABCCommon Polynomial PairPrefix
inductive Kind | B | C
def Kind.m : Kind → ℕ | .B => 20 | .C => 24
def Kind.n : Kind → ℕ | .B => 12 | .C => 8
def Kind.k : Kind → ℕ | .B => 8 | .C => 12
def Kind.relation : Kind → ℝ[X] → ℝ[X] → Prop | .B => Pair | .C => Pair12
def Kind.prefix : Kind → ℝ[X] → ℝ[X] → Base
  | .B => PairBReal.solveBase
  | .C => PairCReal.solveBase
structure Stage (s : Kind) (A W Y : Space ℝ) : Prop where
  run : Grow 3 A
  four : Via A 8 4 W
  five : Via W 12 s.k Y
def Path (s : Kind) (P : ℝ[X]) := P.natDegree = 32 ∧ ∃ A W Y Z,
  Stage s A W Y ∧ Via Y s.m s.n Z ∧ P ∈ Z
def Joint (s : Kind) (G D : ℝ[X]) :=
  (vec s.m G,vec s.n D) ∈ closure (joint s.m s.n s.relation)
end MultiplicationBudget.BCScalar
namespace MultiplicationBudget.BCScalar
open Filter Topology Set ABCCommon Polynomial PairPrefix
variable {A W Y Z : Space ℝ} {G D F f g w P : ℝ[X]} {p : Base} {s : Kind} {m n k : ℕ} {a b c t : ℝ}
def act (a t : ℝ) (P : ℝ[X]) := a • taylor t P
end MultiplicationBudget.BCScalar
namespace MultiplicationBudget.BCScalar
open Filter Topology Set ABCCommon Polynomial PairPrefix
@[local instance 2000] theorem encode._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
abbrev Raw := Fin (32+1) → ℝ
abbrev Coefficients := EuclideanSpace ℝ (Fin (32+1))
def encode : Raw ≃L[ℝ] Coefficients := (PiLp.continuousLinearEquiv 2 ℝ _).symm
def coeffs (P : ℝ[X]) := encode (vec 32 P)
def outputs (s : Kind) : Set Coefficients :=
  {v | ∃ P, Path s P ∧ v = coeffs P}
structure Candidate (s : Kind) where
  G : ℝ[X]
  D : ℝ[X]
  mg : Head s.m G
  md : Head s.n D
  hj : Joint s G D
end MultiplicationBudget.BCScalar
namespace MultiplicationBudget.BCScalar
open Filter Topology Set ABCCommon Polynomial PairPrefix
variable {A W Y Z : Space ℝ} {G D F f g w P : ℝ[X]} {p : Base} {s : Kind} {m n k : ℕ} {a b c t : ℝ}
def oldSpace (x : Candidate s) (t : ℝ) : Set Coefficients :=
  {y | ∃ w ∈ V (s.prefix x.G x.D), y = coeffs (taylor t w)}
def product (x : Candidate s) (a t : ℝ) := coeffs (act a t (x.G*x.D))
structure Affine (s : Kind) where
  x : Candidate s
  a : ℝ
  t : ℝ
  ha : a ≠ 0
end MultiplicationBudget.BCScalar
namespace MultiplicationBudget.MeanPair
open Polynomial ABCCommon Topology Filter Set Metric
@[local instance 2000] theorem asEuclidean._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
abbrev Coeff (n : ℕ) := EuclideanSpace ℝ (Fin (n+1))
def asEuclidean (n : ℕ) : Row n ≃L[ℝ] Coeff n := (PiLp.continuousLinearEquiv 2 ℝ _).symm
end MultiplicationBudget.MeanPair
namespace MultiplicationBudget.AScalar
open Polynomial ABCCommon MeanPair
def Path (p : ℝ[X]) := p.natDegree = 32 ∧
  ∃ U V W Y, Grow 3 U ∧ Via U 8 4 V ∧ Via V 12 4 W ∧ Via W 16 16 Y ∧ p ∈ Y
def act (α t : ℝ) (p : ℝ[X]) := α • taylor t p
end MultiplicationBudget.AScalar
namespace MultiplicationBudget.AScalar
open Polynomial ABCCommon MeanPair
variable {H D M Q S f g w p q F G r : ℝ[X]} {a b c d e z μ κ α t : ℝ} {U V W Y : Space ℝ} {m n : ℕ}
def clean (M D : ℝ[X]) := correct M 11 (resR M D)
def tailR (M D : ℝ[X]) := clean M D - D*quotient 12 M D
def qa (M D : ℝ[X]) := (quotient 12 M D).coeff 2
def qb (M D : ℝ[X]) := (quotient 12 M D).coeff 1
def guarded (M D : ℝ[X]) := Guard D (tailR M D) (qa M D) (qb M D)
def prefixH (M D : ℝ[X]) := (recover D (tailR M D) (qa M D) (qb M D)).oct
def supplied (M D : ℝ[X]) := addRow (addRow E (prefixH M D)) D
def scalar (M D w : ℝ[X]) (κ : ℝ) := M^2 - C κ * D^2 + w
structure Candidate where
  mean : ℝ[X]
  diff : ℝ[X]
  readout : ℝ[X]
  weight : ℝ
  scale : ℝ
  shift : ℝ
  hm : Centered 16 mean
  hd : Centered 12 diff
  hg : guarded mean diff
  hw : readout ∈ supplied mean diff
  hk : 0 < weight
  hs : scale ≠ 0
def Candidate.image (z : Candidate) :=
  act z.scale z.shift (scalar z.mean z.diff z.readout z.weight)
def Candidate.R (z : Candidate) := resR z.mean z.diff
end MultiplicationBudget.AScalar
namespace MultiplicationBudget.AScalar
open Polynomial ABCCommon MeanPair
variable {H D M Q S f g w p q F G r : ℝ[X]} {a b c d e z μ κ α t : ℝ} {U V W Y : Space ℝ} {m n : ℕ}
open Filter Topology Set
def coeffs (n : ℕ) (p : ℝ[X]) : Coeff n := asEuclidean n (vec n p)
def outputs : Set (Coeff 32) := { y | ∃ p : ℝ[X], Path p ∧ y = coeffs 32 p }
end MultiplicationBudget.AScalar
namespace MultiplicationBudget.AScalar
open Polynomial ABCCommon MeanPair
variable {H D M Q S f g w p q F G r : ℝ[X]} {a b c d e z μ κ α t : ℝ} {U V W Y : Space ℝ} {m n : ℕ}
lemma coeffs_add (n : ℕ) (p q : ℝ[X]) : coeffs n (p+q) = coeffs n p + coeffs n q := by
  rw [coeffs,coeffs,coeffs,←map_add]
  congr 1
lemma coeffs_smul (n : ℕ) (c : ℝ) (p : ℝ[X]) : coeffs n (c • p) = c • coeffs n p := by
  rw [coeffs,coeffs,←map_smul]
  congr 1
/-- Unfold the coefficient formula before constructing the linear map,
as in the separate modules. This keeps its two field proofs unchanged. -/
def rebuild_coefficients (n : ℕ) (x : Row n) :
    rebuild n x = ∑ i : Fin (n+1), C (x i) * X^i.val := by
  simp only [rebuild]
def decodeLin (n : ℕ) : Coeff n →ₗ[ℝ] ℝ[X] where
  toFun x := rebuild n ((asEuclidean n).symm x)
  map_add' x y := by
    simp only [map_add,rebuild,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [map_smul, RingHom.id_apply,rebuild,Pi.smul_apply,smul_eq_mul,
      map_mul,smul_eq_C_mul,Finset.mul_sum,mul_assoc]
def encodeLin (n : ℕ) : ℝ[X] →ₗ[ℝ] Coeff n where
  toFun := coeffs n
  map_add' := coeffs_add n
  map_smul' := coeffs_smul n
def transform (α τ : ℝ) : Coeff 32 →L[ℝ] Coeff 32 :=
  LinearMap.toContinuousLinearMap
    ((encodeLin 32).comp ((α • taylor τ).comp (decodeLin 32)))
end MultiplicationBudget.AScalar
namespace MultiplicationBudget.AScalar
open Polynomial ABCCommon MeanPair
variable {H D M Q S f g w p q F G r : ℝ[X]} {a b c d e z μ κ α t : ℝ} {U V W Y : Space ℝ} {m n : ℕ}
@[local instance 2000] theorem Candidate.penalty._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
def Candidate.penalty (z : Candidate) :=
  ‖transform z.scale z.shift‖ * |z.R| * (2*‖coeffs 16 z.mean‖ + |z.R|)
end MultiplicationBudget.AScalar
namespace MultiplicationBudget.AScalar
open Polynomial ABCCommon MeanPair
variable {H D M Q S f g w p q F G r : ℝ[X]} {a b c d e z μ κ α t : ℝ} {U V W Y : Space ℝ} {m n : ℕ}
open Metric Set
def score (y : Coeff 32) (z : Candidate) :=
  dist y (coeffs 32 z.image) + z.penalty
end MultiplicationBudget.AScalar
namespace MultiplicationBudget.AScalar
open Polynomial ABCCommon MeanPair
variable {H D M Q S f g w p q F G r : ℝ[X]} {a b c d e z μ κ α t : ℝ} {U V W Y : Space ℝ} {m n : ℕ}
def wire (v : Fin 35 → ℝ) := Rank32.wire .square16 (fun i => C (v i)) X
end MultiplicationBudget.AScalar
namespace MultiplicationBudget.AScalar
open Polynomial ABCCommon MeanPair
variable {H D M Q S f g w p q F G r : ℝ[X]} {a b c d e z μ κ α t : ℝ} {U V W Y : Space ℝ} {m n : ℕ}
open Filter Set Topology Metric
def rawImage := Set.range (fun v => coeffs 32 (wire v))
end MultiplicationBudget.AScalar
namespace MultiplicationBudget.BCWire.B
open Filter Topology Set ABCCommon Polynomial
open AScalar BCScalar
def original (v : Fin 35 → ℝ) := Rank32.wire .product20 (fun i => C (v i)) X
end MultiplicationBudget.BCWire.B
namespace MultiplicationBudget.BCWire.C
open Filter Topology Set ABCCommon Polynomial
open AScalar BCScalar
def original (v : Fin 35 → ℝ) := Rank32.wire .product24 (fun i => C (v i)) X
end MultiplicationBudget.BCWire.C
namespace MultiplicationBudget.BCWire
open Filter Topology Set ABCCommon Polynomial
open AScalar BCScalar
open Metric
/-- Keep the source module’s two-branch eliminator separate from Kind.m. -/
abbrev original.match_1.{u_1} (motive : Kind → Sort u_1) (x : Kind)
    (h_1 : (_ : Unit) → motive Kind.B) (h_2 : (_ : Unit) → motive Kind.C) : motive x :=
  @Kind.casesOn (fun x => motive x) x (h_1 Unit.unit) (h_2 Unit.unit)
def original : Kind → (Fin 35 → ℝ) → ℝ[X] :=
  fun x => original.match_1 (fun _ => (Fin 35 → ℝ) → ℝ[X]) x
    (fun _ => B.original) (fun _ => C.original)
def imageSet (s : Kind) := Set.range (fun v => BCScalar.coeffs (original s v))
def value (s : Kind) (y : Coefficients) :=
  ⨅ z : Affine s, infDist (y-product z.x z.a z.t) (oldSpace z.x z.t)
end MultiplicationBudget.BCWire
namespace MultiplicationBudget.RegularB
open Set Metric PairB
def eucl : Triple ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := MeanPair.asEuclidean 2
end MultiplicationBudget.RegularB
namespace MultiplicationBudget.RegularB
open Set Metric PairB ABCCommon PairBReal PairPrefix Topology Filter
abbrev EPair := MeanPair.Coeff 20 × MeanPair.Coeff 12
def encode : Ordinary ≃L[ℝ] EPair :=
  (MeanPair.asEuclidean 20).prodCongr (MeanPair.asEuclidean 12)
def actual := joint 20 12 Pair
def cost (u : Ordinary) := infDist (encode u) (encode '' actual)
def raw (u : Ordinary) := recover (normal 20 (fromVec 20 u.1)) (normal 12 (fromVec 12 u.2))
end MultiplicationBudget.RegularB
namespace MultiplicationBudget.RegularB
open Set Metric PairB ABCCommon PairBReal PairPrefix Polynomial
@[local instance 2000] theorem loss._proof_2 : @NeZero Nat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0))) (7 + 1) := Nat.instNeZeroSucc
@[local instance 2000] theorem loss._proof_1 : @NeZero Nat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0))) (3 + 1) := Nat.instNeZeroSucc
@[local instance 2000] theorem exterior._proof_1 : @NeZero Nat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0))) (2 + 1) := Nat.instNeZeroSucc
def exterior (v w : Triple) : Triple :=
  ![v 0*w 1-v 1*w 0,v 0*w 2-v 2*w 0,v 1*w 2-v 2*w 1]
def loss (z : Data) (q : ℝ × ℝ) : ℝ :=
  |q.2*z.2.1 2+q.1*z.1 4| + |q.2*z.2.1 3+q.1*z.1 7| +
    ‖eucl (exterior (x z) (hom z q.1 q.2))‖
/-- The head error plus the infimum of the exterior-coordinate residual on the unit circle. -/
def eta (G D : ℝ[X]) :=
  |PairLaurent.errorB G D| + sInf (loss (recover (PairLaurent.corrected G D) D) '' circle)
end MultiplicationBudget.RegularB
namespace MultiplicationBudget.PairBSmooth
open Filter Topology Set ABCCommon Polynomial
open PairB PairBReal PairPrefix PairLaurent Metric
variable {u : Ordinary} {G D : ℝ[X]} {K : Set Ordinary}
def slice (u : Ordinary) :=
  Head 20 (fromVec 20 u.1) ∧ Head 12 (fromVec 12 u.2)
end MultiplicationBudget.PairBSmooth
namespace MultiplicationBudget.Upper
open Polynomial
def coefficientOutputs (r : ℕ) : Set (Fin (r+1) → ℝ) :=
  {v | ∃ p : ℝ[X], ∃ n ≤ 6, Computes (inputs ℝ) n p ∧
    p.natDegree=r ∧ ∀ i : Fin (r+1), v i = p.coeff i}
end MultiplicationBudget.Upper
namespace MultiplicationBudget
open Polynomial
/-- Every real target of the exact prescribed degree lies in the closure of the six-product outputs of that degree. -/
def SixDenseAt (r : ℕ) : Prop := ∀ v : Fin (r+1) → ℝ, v (Fin.last r) ≠ 0 →
  v ∈ closure (Upper.coefficientOutputs r)
/-- Maximum same-degree real density threshold at budget six. -/
noncomputable def dSix : ℕ := sSup {r | SixDenseAt r}
end MultiplicationBudget
namespace MultiplicationBudget.Classify32
open Polynomial Rank32
def dominantOutputs : Set (Fin 33 → ℝ) :=
  {v | v (Fin.last 32)≠0 ∧ ∃ s : Rank32.Shape, ∃ t : Fin 35→ℝ, ∀ i : Fin 33,
    v i = (Rank32.wire s (fun j=>C (t j)) X).coeff i}
end MultiplicationBudget.Classify32
namespace MultiplicationBudget.JointDensity
open Set Metric Polynomial BCScalar
/-- Encode degree-32 outputs in the real Euclidean coefficient space. -/
def exactOutputs : Set Coefficients := encode '' Classify32.dominantOutputs
def charts : Set Coefficients := AScalar.outputs ∪ outputs .B ∪ outputs .C
def allWeights : Set Coefficients := AScalar.rawImage ∪ BCWire.imageSet .B ∪ BCWire.imageSet .C
end MultiplicationBudget.JointDensity
namespace MultiplicationBudget.JointDensity
open Set Metric BCScalar Topology Filter
def shell : Set Coefficients := Metric.sphere 0 1
/-- Largest distance from the coefficient unit sphere to the given set. -/
def worst (K : Set Coefficients) : ℝ := sSup ((fun x => infDist x K) '' shell)
def exactShell := {x : Coefficients | x ∈ shell ∧ x (Fin.last 32) ≠ 0}
end MultiplicationBudget.JointDensity

/-! ## Compared statements -/
namespace MultiplicationBudget.PairC
open Filter Topology Set ABCCommon
variable {p : Base} {K N : Six} {x : Four} {a : Aux} {j b r s t : ℝ} {y : Data}
/-- At reciprocal parameter zero the closure of the positive C tail is exactly the specified locus at infinity. -/
theorem positive_iff (y : Data) :
    (y,(0:ℝ)) ∈ closure tailGraph ↔ atInfinity y := by sorry
/-- The C criterion describes the closed set obtained from regular C data. -/
theorem criterion_iff (y : Data) : y ∈ closure regular ↔ criterion y := by sorry
end MultiplicationBudget.PairC
namespace MultiplicationBudget.PairCReal
open Filter Topology Set ABCCommon Polynomial PairC PairPrefix
variable {p : Base} {a : Aux} {N : Six} {x u v : Four} {y : Data} {f g P D : ℝ[X]} {b c d e h j : ℝ}
/-- The original degree-12 by degree-12 C pair closure is equivalent to the head equation and recovered trial test. -/
theorem joint_iff (hp : Head 24 P) (hd : Head 8 D) :
    (vec 24 P,vec 8 D) ∈ closure (joint 24 8 Pair12) ↔
      HeadOK P D ∧ criterion (recover P D) := by sorry
end MultiplicationBudget.PairCReal
namespace MultiplicationBudget.PairLaurent
open Filter Topology Set ABCCommon Polynomial
open MeanPair PairPrefix
variable {u v : PS} {m n : ℕ} {G D P : ℝ[X]}
/-- In centered monic coordinates, B requires the Laurent residue and the finite-or-infinite trial test. -/
theorem joint_B (hg : Head 20 G) (hd : Head 12 D) :
    (vec 20 G,vec 12 D) ∈ closure (joint 20 12 Pair) ↔
    PowerSeries.coeff 5 (reverseAt 24 (D^2) * (reverseAt 20 G)⁻¹) = 0 ∧
    PairB.criterion (PairBReal.recover G D) := by sorry
/-- For centered monic inputs the C joint closure is characterized by the normalized square root, one Laurent coefficient and the trial criterion. -/
theorem joint_C (hp : Head 24 P) (hd : Head 8 D) :
    (vec 24 P,vec 8 D) ∈ closure (joint 24 8 Pair12) ↔
    ∃! u : PS, Root24 P u ∧ PowerSeries.coeff 5 (u*(reverseAt 8 D)⁻¹) = 0 ∧
      PairC.criterion (PairCReal.recover P D) := by sorry
end MultiplicationBudget.PairLaurent
namespace MultiplicationBudget.RegularB
open Set Metric PairB ABCCommon PairBReal PairPrefix Polynomial
/-- The explicit residual of the centered monic B pair vanishes exactly on the true joint closure. -/
theorem eta_zero {G D : ℝ[X]} (hg : Head 20 G) (hd : Head 12 D) :
    eta G D = 0 ↔ (vec 20 G, vec 12 D) ∈ closure actual := by sorry
/-- On one compact set with the indicated coordinate fixed to one, every exponent larger than one half fails for any positive constant. -/
theorem sharp_compact :
    ∃ K : Set Ordinary, IsCompact K ∧
      (∀ u ∈ K, Head 20 (fromVec 20 u.1) ∧ Head 12 (fromVec 12 u.2) ∧ (raw u).1 4 = 1) ∧
      ∀ a : ℝ, 1/2 < a → ∀ M : ℝ, 0 < M → ∃ u ∈ K,
        M * (eta (fromVec 20 u.1) (fromVec 12 u.2))^a < cost u := by sorry
end MultiplicationBudget.RegularB
namespace MultiplicationBudget.BUniform
open Set Metric PairB ABCCommon PairBReal PairPrefix
/-- The B distance is bounded below by a positive multiple of the residual and above by a positive multiple of its square root on every compact subset of the slice. -/
theorem published_uniform_error {K : Set Ordinary} (hK : IsCompact K)
    (h : ∀ u ∈ K, PairBSmooth.slice u) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ G D : Polynomial ℝ, Head 20 G → Head 12 D →
      (vec 20 G,vec 12 D) ∈ K →
      c*RegularB.eta G D ≤ RegularB.cost (vec 20 G,vec 12 D) ∧
      RegularB.cost (vec 20 G,vec 12 D) ≤ C*Real.sqrt (RegularB.eta G D) := by sorry
end MultiplicationBudget.BUniform
namespace MultiplicationBudget.JointDensity
open Set Metric Polynomial BCScalar
/-- Allowing arbitrary weights in the three templates preserves their closed union. -/
theorem weights_closure : closure allWeights = closure charts := by sorry
/-- The closure of the exact-degree output set equals the closure of the union of the three histories. -/
theorem exact_closure : closure exactOutputs = closure charts := by sorry
/-- The minimum over the three affine games at a single target gives its distance to the exact-degree output closure. -/
theorem single_target_minimum (y : Coefficients) :
    infDist y (closure exactOutputs) =
      min (min (⨅ z : AScalar.Candidate, AScalar.score y z) (BCWire.value .B y))
        (BCWire.value .C y) := by sorry
end MultiplicationBudget.JointDensity
namespace MultiplicationBudget.JointDensity
open Set Metric BCScalar Topology Filter
/-- The worst common-target minimum is attained on the unit sphere. -/
theorem worst_attained_three :
    ∃ y ∈ shell, worst (closure exactOutputs) =
      min (min (⨅ z : AScalar.Candidate, AScalar.score y z) (BCWire.value .B y))
        (BCWire.value .C y) ∧
      ∀ x ∈ shell, min (min (⨅ z : AScalar.Candidate, AScalar.score x z)
        (BCWire.value .B x)) (BCWire.value .C x) ≤
        min (min (⨅ z : AScalar.Candidate, AScalar.score y z) (BCWire.value .B y))
          (BCWire.value .C y) := by sorry
/-- Unit vectors of exact degree 32 are dense in the full unit sphere of coefficients. -/
theorem exact_shell_dense {x : Coefficients} (hx : x ∈ shell) : x ∈ closure exactShell := by sorry
/-- Taking the supremum of distances over the exact-degree shell gives the same value as on the full sphere. -/
theorem shell_supremum (K : Set Coefficients) :
    IsLUB ((fun x => infDist x K) '' exactShell) (worst K) := by sorry
/-- At six products the threshold is 32 if and only if the worst common-target distance is zero. -/
theorem dSix_iff_zero : dSix = 32 ↔ worst (closure exactOutputs) = 0 := by sorry
end MultiplicationBudget.JointDensity
