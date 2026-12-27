/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at
    https://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
/- The polygon predicates and dimension/orientation instances retain the Formal Conjectures
2025 copyright and Apache-2.0 terms. Other definitions are from the paper source snapshot;
this private adaptation preserves their expressions. -/
module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.List.Duplicate
public import Mathlib.Data.List.MinMax
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Affine
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Algebraic.Cardinality
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Order.Archimedean
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.NhdsWithin
public import Mathlib.Topology.Order.Compact
@[expose] public section
set_option autoImplicit false
/-! Source: PolygonXC.Basic -/
noncomputable section
set_option autoImplicit false
namespace PolygonXC
def Width {I J : Type} (M : I → J → ℝ) (r : ℕ) : Prop :=
  ∃ U : I → Fin r → ℝ, (∀ i k, 0 ≤ U i k) ∧
    ∀ j, ∃ c : Fin r → ℝ, (∀ k, 0 ≤ c k) ∧ ∀ i, M i j = ∑ k, U i k * c k
structure Chain {I : Type} [LinearOrder I] (x y : I → ℝ) : Prop where
  mono : StrictMono x
  turn : ∀ i j k, i < j → j < k →
    (y j - y i) * (x k - x j) < (y k - y j) * (x j - x i)
def lineVal {I : Type} (x y : I → ℝ) (i : I) (l : ℝ × ℝ) : ℝ :=
  y i - l.1 * x i + l.2
abbrev Lines {I : Type} (x y : I → ℝ) :=
  {l : ℝ × ℝ // ∀ i, 0 ≤ lineVal x y i l}
def lowerSlack {I : Type} (x y : I → ℝ) (i : I) (l : Lines x y) : ℝ :=
  lineVal x y i l.1
def ChainBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (x y : Fin n → ℝ), Chain x y →
    ∃ r : ℕ, (r : ℝ) ≤ C * Real.sqrt n ∧ Width (lowerSlack x y) r
end PolygonXC
end
/-! Source: PolygonXC.Samples -/
noncomputable section
set_option autoImplicit false
namespace PolygonXC
def Supports {I : Type} [LinearOrder I] (x y s : I → ℝ) : Prop :=
  StrictMono s ∧ ∀ i j, i ≠ j → 0 < y i - y j - s j * (x i - x j)
abbrev Samples (n m k : ℕ) := Fin k → Fin 5 → Fin (m + 2) → Fin n
def extent {n m k : ℕ} (x : Fin n → ℝ) (b : Samples n m k) (i : Fin k) (j : Fin 5) : ℝ :=
  x (b i j ⊤) - x (b i j ⊥)
end PolygonXC
end
/-! Source: PolygonXC.Axis -/
noncomputable section
set_option autoImplicit false
namespace PolygonXC
variable {I : Type} [LinearOrder I]
variable {x y : I → ℝ}
structure Axis (I : Type) [LinearOrder I] where
  x : I → ℝ
  y : I → ℝ
  s : I → ℝ
  mx : StrictMono x
  ms : StrictMono s
  strict : ∀ i j, i ≠ j → 0 < y i - y j - s j * (x i - x j)
namespace Axis
variable (p : Axis I)
def d (i j : I) := p.y i - p.y j - p.s j * (p.x i - p.x j)
end Axis
end PolygonXC
end
/-! Source: PolygonXC.Frame -/
noncomputable section
set_option autoImplicit false
namespace PolygonXC
variable {I K : Type} [LinearOrder I] [LinearOrder K]
structure Frame (I K : Type) [LinearOrder I] [LinearOrder K] where
  L : K → Fin 5 → I
  R : K → Fin 5 → I
  strict : ∀ i j, L i j < R i j
  next : ∀ i a b, a < b → R i a < L i b
  apart : ∀ i j, i < j → ∀ a b, R i a < L j b
namespace Frame
variable (q : Frame I K) (p : Axis I)
def span (f : I → ℝ) (i : K) (a : Fin 5) := f (q.R i a) - f (q.L i a)
def area (i : K) (a : Fin 5) := q.span p.x i a * q.span p.s i a
def cap (i : K) := q.area p i 2
def Has (i : K) (v : I) := q.L i 2 ≤ v ∧ v ≤ q.R i 2
end Frame
end PolygonXC
end
/-! Source: PolygonXC.Costs -/
noncomputable section
set_option autoImplicit false
namespace PolygonXC.Frame
variable {I K : Type} [LinearOrder I] [LinearOrder K]
variable (q : Frame I K) (p : Axis I) (v : K → I)
def EndAt (i : K) (a : I) : Prop := a = q.L i 2 ∨ a = q.R i 2
def Scaled : Prop :=
  ∃ α : K → ℝ, (∀ i, 0 < α i) ∧
    ∀ i j a, q.EndAt i a → α i * p.d (v i) a ≤ α j * p.d (v j) a
variable {q p v} {C : K → K → ℝ}
namespace Costs
end Costs
end PolygonXC.Frame
end
/-! Source: PolygonXC.CyclePath -/
noncomputable section
set_option autoImplicit false
namespace PolygonXC.Cycle
variable {ι : Type*}
/-- Product along the path from `s` to `t` with intermediate vertices `l`. -/
def cost (C : ι → ι → ℝ) (s : ι) (l : List ι) (t : ι) : ℝ :=
  match l with
  | [] => C s t
  | a :: r => C s a * cost C a r t
variable {C : ι → ι → ℝ}
variable [LinearOrder ι]
/-- The upward four-point comparison, stable under equality of the outer pairs. -/
def Ordered (C : ι → ι → ℝ) : Prop :=
  ∀ a b c d, a < b → b < c → c < d → C a d * C b c ≤ C a c * C b d
end PolygonXC.Cycle
end
/-! Source: PolygonXC.CyclePay -/
noncomputable section
set_option autoImplicit false
namespace PolygonXC.Cycle
variable {ι : Type*} [LinearOrder ι] {C : ι → ι → ℝ}
/-- A cost of `z` covers the descending portion through the cut `(s,t]`. -/
def Payment (C : ι → ι → ℝ) (s t : ι) (z : ℝ) : Prop :=
  1 ≤ z ∧ ∃ f : ι → ℝ, (∀ k, 0 < f k) ∧ (∀ l, l ≤ s → f l = 1) ∧
    (∀ k, s < k → k ≤ t → 1 ≤ z * f k) ∧
    (∀ k l, s < k → k ≤ t → l < k → f k ≤ C k l * f l)
end PolygonXC.Cycle
end
/-! Source: PolygonXC.Guard -/
noncomputable section
set_option autoImplicit false
namespace PolygonXC.Blocks
/-- Both orientations of the last two spans dominate the centre. -/
structure Uniform (X S : Fin 5 → ℝ) : Prop where
  up : X 2 * S 2 ≤ X 4 * S 3
  down : X 2 * S 2 ≤ X 3 * S 4
/-- An alternative sufficient condition using one left and two right spans. -/
structure Skew (X S : Fin 5 → ℝ) : Prop where
  wide : X 2 ≤ X 4
  steep : S 2 ≤ S 1
  cover : X 2 * S 2 ≤ X 4 * S 3
def Ready (d : Fin 3) (X S : Fin 5 → ℝ) : Prop :=
  if d = 0 then Uniform X S else if d = 1 then Skew X S else Skew S X
abbrev Colour := Bool × Fin 3
def flip {n : ℕ} {α : Type} (b : Bool) (x : Fin n → α) : Fin n → α :=
  if b then fun i => x i.rev else x
def Suitable (d : Colour) (X S : Fin 5 → ℝ) : Prop :=
  Ready d.2 (flip d.1 X) (flip d.1 S)
end PolygonXC.Blocks
namespace PolygonXC.Frame
open Blocks
variable {I K : Type} [LinearOrder I] [LinearOrder K] (q : Frame I K) (p : Axis I)
end PolygonXC.Frame
end
/-! Source: PolygonXC.Choose -/
noncomputable section
set_option autoImplicit false
namespace PolygonXC.Blocks
abbrev Spans := Fin 14 → ℝ
variable {X S : Spans} {a b c d : Fin 14}
end PolygonXC.Blocks
end
/-! Source: PolygonXC.Extraction -/
noncomputable section
set_option autoImplicit false
namespace PolygonXC.Blocks
structure Separated {n m k : ℕ} (x s : Fin n → ℝ) (b : Samples n m k) : Prop where
  inside : ∀ i, StrictMono (b i 2)
  ends : ∀ i j, b i j ⊥ < b i j ⊤
  between : ∀ i j j', j < j' → ∀ a a', b i j a < b i j' a'
  apart : ∀ i i', i < i' → ∀ j j' a a', b i j a < b i' j' a'
  ready : ∃ d, ∀ i, Suitable d (extent x b i) (extent s b i)
end PolygonXC.Blocks
end
/-! Source: PolygonXC.GlobalColumns -/
noncomputable section
set_option autoImplicit false
namespace PolygonXC
variable {I : Type} {r s : ℕ}
/-- Nonnegative combination of the columns of a matrix. -/
def Represented (U : I → Fin r → ℝ) (f : I → ℝ) : Prop :=
  ∃ c : Fin r → ℝ, (∀ k, 0 ≤ c k) ∧ ∀ i, f i = ∑ k, U i k * c k
end PolygonXC
end
/-! Source: PolygonXC.GlobalDefs -/
section
scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
open EuclideanGeometry
open scoped EuclideanGeometry Matrix
namespace PolygonExtensionComplexity
/-- A set $P \subseteq \mathbb{R}^2$ admits a *linear extended formulation* of size $m$ if there
exist $d, k \in \mathbb{N}$, matrices $A \in \mathbb{R}^{m \times d}$ and
$E \in \mathbb{R}^{k \times d}$, vectors $b \in \mathbb{R}^m$ and $c \in \mathbb{R}^k$, and a
linear map $\pi : \mathbb{R}^d \to \mathbb{R}^2$ such that the polyhedron
$Q = \{z \in \mathbb{R}^d : A z \le b,\; E z = c\}$ is nonempty, bounded, and satisfies
$\pi(Q) = P$. -/
def HasExtendedFormulation (P : Set ℝ²) (m : ℕ) : Prop :=
  ∃ (d k : ℕ) (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (E : Matrix (Fin k) (Fin d) ℝ) (c : Fin k → ℝ)
    (π : (Fin d → ℝ) →ₗ[ℝ] ℝ²),
    let Q : Set (Fin d → ℝ) := {z | A *ᵥ z ≤ b ∧ E *ᵥ z = c}
    Q.Nonempty ∧ Bornology.IsBounded Q ∧ π '' Q = P
/-- The *linear extension complexity* $\mathrm{xc}(P)$ of a polytope $P \subseteq \mathbb{R}^2$ is
the minimum number of linear inequalities defining a nonempty bounded polyhedron that projects
linearly onto $P$. -/
noncomputable def extensionComplexity (P : Set ℝ²) : ℕ :=
  sInf {m : ℕ | HasExtendedFormulation P m}
end PolygonExtensionComplexity
end
/-! Source: PolygonXC.Solution -/
section
set_option autoImplicit false
open scoped EuclideanGeometry Finset
noncomputable instance Module.orientedEuclideanSpaceFinTwo : Module.Oriented ℝ ℝ² (Fin 2) :=
  ⟨Basis.orientation <| PiLp.basisFun 2 _ _⟩
/-- Two dimensional euclidean space is two-dimensional. -/
instance fact_finrank_euclideanSpace_fin_two : Fact (Module.finrank ℝ ℝ² = 2) :=
  ⟨finrank_euclideanSpace_fin⟩
open scoped EuclideanGeometry
open scoped Real
namespace EuclideanGeometry
variable {V P : Type*} {n : ℕ}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
variable [Module.Oriented ℝ V (Fin 2)] [Fact (Module.finrank ℝ V = 2)] {p : Fin n → P}
/-- The statement that a sequence of points form a counter-clockwise convex polygon. -/
def IsCcwConvexPolygon (p : Fin n → P) : Prop :=
  ∀ ⦃i j k⦄, i < j → j < k → (∡ (p i) (p j) (p k)).sign = 1
/-- The statement that a sequence of points form a convex polygon. -/
def IsConvexPolygon {n : ℕ} (p : Fin n → P) : Prop :=
  IsCcwConvexPolygon p ∨ IsCcwConvexPolygon fun i => p (-i)
end EuclideanGeometry
open EuclideanGeometry
namespace PolygonExtensionComplexity
end PolygonExtensionComplexity
end
/-! Source: PolygonXC.Worst -/
noncomputable section
set_option autoImplicit false
open EuclideanGeometry
open scoped EuclideanGeometry
namespace PolygonExtensionComplexity
def costs (n : ℕ) : Set ℝ :=
  {z | ∃ p : Fin n → ℝ², IsConvexPolygon p ∧
    (extensionComplexity (convexHull ℝ (Set.range p)) : ℝ) = z}
def worst (n : ℕ) := sSup (costs n)
end PolygonExtensionComplexity
end
/-! Source: StructureCompetition.Basic -/
section
namespace StructureCompetition
variable {X : Type*} [PseudoMetricSpace X] {ι : Type*}
/-- Closed attainable set for strategy `h`: `B_h = closure (S_h)`. -/
def closedAttainable (S : ι → Set X) (h : ι) : Set X :=
  closure (S h)
/-- Global closed attainable set: `L = closure (⋃ h, S_h)`. -/
def globalClosure (S : ι → Set X) : Set X :=
  closure (⋃ h, S h)
/-- Distance error `e_h(x) = dist(x, B_h)`. -/
noncomputable def strategyErr (S : ι → Set X) (h : ι) (x : X) : ℝ :=
  Metric.infDist x (closedAttainable S h)
/-- Pointwise menu error `min_{h ∈ T} e_h(x)` for a nonempty finite menu `T`. -/
noncomputable def menuPointErr (S : ι → Set X) (T : Finset ι) (hT : T.Nonempty) (x : X) : ℝ :=
  T.inf' hT (fun h => strategyErr S h x)
/-- Worst-case error of a nonempty finite menu `T` on test set `K`. -/
noncomputable def menuErr (S : ι → Set X) (K : Set X) (T : Finset ι) (hT : T.Nonempty) : ℝ :=
  sSup (menuPointErr S T hT '' K)
/-- Optimal error `W_j` over nonempty menus of cardinality at most `j`. -/
noncomputable def W (S : ι → Set X) (K : Set X) (j : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ (T : Finset ι) (hT : T.Nonempty), T.card ≤ j ∧ r = menuErr S K T hT }
/-- Adaptive error `W_∞ = sup_{x ∈ K} dist(x, L)`. -/
noncomputable def W_inf (S : ι → Set X) (K : Set X) : ℝ :=
  sSup ((fun x => Metric.infDist x (globalClosure S)) '' K)
/-- Fixed-strategy error `E_fixed = W_1`. -/
noncomputable def E_fixed (S : ι → Set X) (K : Set X) : ℝ :=
  W S K 1
/-- Intrinsic advantage `Γ = W_1 - W_∞`. -/
noncomputable def Gamma (S : ι → Set X) (K : Set X) : ℝ :=
  E_fixed S K - W_inf S K
end StructureCompetition
end
/-! Source: PolygonXC.Strategies -/
noncomputable section
set_option autoImplicit false
open Real
namespace PolygonXC.Dictionary
open StructureCompetition Set
variable {n m j r : ℕ}
abbrev Dict (n r : ℕ) := Fin n → Fin r → Icc (0 : ℝ) 1
abbrev Coef (r : ℕ) := Fin r → Icc (0 : ℝ) 2
def readout (D : Dict n r) (a : Coef r) (i : Fin n) : ℝ :=
  ∑ k, (D i k).val * (a k).val
def strategy (D : Dict n r) : Set (Fin n → ℝ) := range (readout D)
def columns {L : Type} (A : Fin n → L → ℝ) : L → Fin n → ℝ := fun l i => A i l
def outputs (n m r j : ℕ) : Set (Fin m → Fin n → ℝ) :=
  ⋃ σ : Fin m → Fin j, range
    (fun p : (Fin j → Dict n r) × (Fin m → Coef r) =>
      fun l => readout (p.1 (σ l)) (p.2 l))
def menuValue (A : Fin n → Fin m → ℝ) (r j : ℕ) :=
  W (strategy (n:=n) (r:=r)) (range (columns A)) j
end PolygonXC.Dictionary
end
/-! Source: PolygonXC.Planar -/
noncomputable section
set_option autoImplicit false
namespace PolygonXC
variable {n m j k r : ℕ} {A : Fin n → Fin m → ℝ} {C : ℝ}
/-- Columns are nonnegative multiples of affine values at planar parameters. -/
def Planar (A : Fin n → Fin m → ℝ) : Prop :=
  ∃ x y s : Fin m → ℝ, (∀ l, 0 ≤ s l) ∧
    ∀ i, ∃ a b c : ℝ, (∀ l, 0 ≤ a * x l + b * y l + c) ∧
      ∀ l, A i l = s l * (a * x l + b * y l + c)
namespace Dictionary
end Dictionary
end PolygonXC
end
/-! Source: PolygonXC.Tangent -/
noncomputable section
set_option autoImplicit false
namespace PolygonXC.Dictionary
variable {n k j r : ℕ}
def mass (u : ℝ) := 1 + u ^ 2
def tangent (t : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i l => (t i - t l)^2 / (mass (t i) * mass (t l)))
end PolygonXC.Dictionary
end
/-! Source: PolygonXC.Capacity -/
noncomputable section
set_option autoImplicit false
namespace PolygonXC.Dictionary
open StructureCompetition Set
variable {n m j k r : ℕ} {C : ℝ}
/-- One uniform width that works for all row counts and all bounded
nonnegative matrices of real rank at most three with the indicated column count. -/
def Universal (m r j : ℕ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ A : Matrix (Fin n) (Fin m) ℝ,
    (∀ i l, 0 ≤ A i l ∧ A i l ≤ 1) → A.rank ≤ 3 → menuValue A r j = 0
end PolygonXC.Dictionary
end
/-! Source: PolygonXC.Stability -/
noncomputable section
set_option autoImplicit false
namespace PolygonXC.Dictionary
open StructureCompetition Set
variable {n m j r : ℕ}
def adaptive (A : Fin n → Fin m → ℝ) (r : ℕ) :=
  W_inf (strategy (n := n) (r := r)) (range (columns A))
end PolygonXC.Dictionary
end
/-! Source: PolygonXC.Strip -/
noncomputable section
set_option autoImplicit false
namespace PolygonXC.Dictionary
variable {n k r : ℕ} {a b C : ℝ} {t : Fin n → ℝ}
def sweep (t : Fin n → ℝ) (u : ℝ) (i : Fin n) :=
  (t i - u)^2 / (mass (t i) * mass u)
end PolygonXC.Dictionary
end
/-! Source: PolygonXC.Curve -/
noncomputable section
set_option autoImplicit false
namespace PolygonXC.Dictionary
open StructureCompetition Set
variable {n k r j : ℕ} [NeZero n] {C : ℝ} {t : Fin n → ℝ}
def mark (t : Fin n → ℝ) (i : ℕ) := t ⟨min i (n-1), lt_of_le_of_lt (min_le_right i (n-1)) (Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one)⟩
def curve (t : Fin n → ℝ) :=
  sweep t '' Set.Icc (mark t 0) (mark t n)
def curveErr (t : Fin n → ℝ) (r j : ℕ) :=
  W (strategy (n := n) (r := r)) (curve t) j
end PolygonXC.Dictionary
end
/-! Source: PolygonXC.Adaptive -/
noncomputable section
set_option autoImplicit false
namespace PolygonXC.Dictionary
open StructureCompetition Set Filter
open scoped Topology
variable {n r j : ℕ} [NeZero n] {t : Fin n → ℝ}
def curveLimit (t : Fin n → ℝ) (r : ℕ) :=
  W_inf (strategy (n := n) (r := r)) (curve t)
end PolygonXC.Dictionary
end
/-! Source: PolygonXC.CyclePay -/
noncomputable section
set_option autoImplicit false
namespace PolygonXC.Cycle
variable {ι : Type*} [LinearOrder ι] {C : ι → ι → ℝ}
theorem closed_cost (hp : ∀ i j, 0 < C i j) (hd : ∀ i, C i i = 1)
    (ho : Ordered C) (ht : Ordered (fun i j => C j i))
    (he : ∀ i j, i < j → Payment C i j (C i j))
    (n : ℕ) (s : ι) (l : List ι) (hlen : l.length < n) :
    1 ≤ cost C s l s := by
  sorry
end PolygonXC.Cycle
end
/-! Source: PolygonXC.Cycle -/
noncomputable section
set_option autoImplicit false
namespace PolygonXC
theorem cycle_scaling {I : Type*} [Fintype I] [LinearOrder I] (C : I → I → ℝ)
    (hpos : ∀ i j, 0 < C i j)
    (hdiag : ∀ i, C i i = 1)
    (hup : ∀ a b c d, a < b → b < c → c < d → C a d * C b c ≤ C a c * C b d)
    (hdn : ∀ a b c d, a < b → b < c → c < d → C c b * C d a ≤ C c a * C d b)
    (hge : ∀ i j, i < j → 1 ≤ C i j)
    (hpay : ∀ i j, i < j → ∃ f : I → ℝ, (∀ k, 0 < f k) ∧ (∀ l, l ≤ i → f l = 1) ∧
      (∀ k, i < k → k ≤ j → 1 ≤ C i j * f k) ∧
      (∀ k l, i < k → k ≤ j → l < k → f k ≤ C k l * f l)) :
    ∃ α : I → ℝ, (∀ i, 0 < α i) ∧ ∀ i j, α i ≤ C i j * α j := by
  sorry
end PolygonXC
end
/-! Source: PolygonXC.Choose -/
noncomputable section
set_option autoImplicit false
namespace PolygonXC.Blocks
variable {X S : Spans} {a b c d : Fin 14}
theorem choose_five (X S : Spans) (px : ∀ i, 0 < X i) (ps : ∀ i, 0 < S i) :
    ∃ (d : Colour) (g : Fin 5 → Fin 14), StrictMono g ∧ Suitable d (X ∘ g) (S ∘ g) := by
  sorry
end PolygonXC.Blocks
end
/-! Source: PolygonXC.Normalize -/
noncomputable section
set_option autoImplicit false
namespace PolygonXC.Frame
open Blocks
variable {I K : Type} [LinearOrder I] [LinearOrder K]
variable [Fintype K] (q : Frame I K) (p : Axis I) (v : K → I)
theorem suitable_scale (hv : ∀ i, q.Has i (v i))
    (d : Colour) (h : ∀ i, Suitable d (q.span p.x i) (q.span p.s i)) :
    q.Scaled p v := by
  sorry
end PolygonXC.Frame
end
/-! Source: PolygonXC.Extraction -/
noncomputable section
set_option autoImplicit false
namespace PolygonXC.Blocks
theorem blocks {n m k : ℕ} (x s : Fin n → ℝ)
    (hx : StrictMono x) (hs : StrictMono s)
    (hn : 6 * k * (10 * (m + 2) + 8) ≤ n) :
    ∃ b : Samples n m k, Separated x s b := by
  sorry
theorem bounded_rows {n m k : ℕ} {x y s : Fin n → ℝ} {b : Samples n m k}
    (hc : Chain x y) (hs : Supports x y s) (hb : Separated x s b) :
    Width (fun (u : Fin k × Fin (m + 2)) (l : Lines x y) =>
      lowerSlack x y (b u.1 2 u.2) l) (m + 2 + 5 * k + 1) := by
  sorry
end PolygonXC.Blocks
end
/-! Source: PolygonXC.Chain -/
noncomputable section
set_option autoImplicit false
namespace PolygonXC.Blocks
theorem chain_bound : ChainBound 84 := by
  sorry
end PolygonXC.Blocks
end
/-! Source: PolygonXC.GlobalColumns -/
noncomputable section
set_option autoImplicit false
namespace PolygonXC
variable {I : Type} {r s : ℕ}
theorem affineWidth_of_chainBound {C : ℝ} (hC : 0 < C) (h : ChainBound C)
    {n : ℕ} (hn : 0 < n) (x y : Fin n → ℝ) :
    ∃ (r : ℕ) (U : Fin n → Fin r → ℝ), (r : ℝ) ≤ 2 * C * Real.sqrt n + 5 ∧
      (∀ i k, 0 ≤ U i k) ∧
      ∀ a b c : ℝ, (∀ i, 0 ≤ a * x i + b * y i + c) →
        Represented U (fun i ↦ a * x i + b * y i + c) := by
  sorry
end PolygonXC
end
/-! Source: PolygonXC.GlobalLift -/
noncomputable section
set_option autoImplicit false
open scoped EuclideanGeometry Matrix
open PolygonExtensionComplexity
namespace PolygonXC
variable {n r : ℕ} {U : Fin n → Fin r → ℝ} {p : Fin n → ℝ²}
theorem formulation_of_affineWidth (hn : 0 < n) (p : Fin n → ℝ²) (U : Fin n → Fin r → ℝ)
    (hnn : ∀ i k, 0 ≤ U i k)
    (h : ∀ a b c : ℝ, (∀ i, 0 ≤ a * p i 0 + b * p i 1 + c) →
      Represented U (fun i ↦ a * p i 0 + b * p i 1 + c)) :
    HasExtendedFormulation (convexHull ℝ (Set.range p)) (r + 1) := by
  sorry
end PolygonXC
end
/-! Source: PolygonXC.Global -/
section
set_option autoImplicit false
open scoped EuclideanGeometry
open PolygonExtensionComplexity
namespace PolygonXC
theorem formulation_of_chainBound (C : ℝ) (hC : 0 < C) (h : ChainBound C)
    (n : ℕ) (hn : 0 < n) (p : Fin n → ℝ²) :
    ∃ m : ℕ, HasExtendedFormulation (convexHull ℝ (Set.range p)) m ∧
      (m : ℝ) ≤ 2 * C * Real.sqrt (n : ℝ) + 6 := by
  sorry
end PolygonXC
end
/-! Source: PolygonXC.Solution -/
section
set_option autoImplicit false
open scoped EuclideanGeometry Finset
open scoped EuclideanGeometry
open scoped Real
namespace EuclideanGeometry
variable {V P : Type*} {n : ℕ}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
variable [Module.Oriented ℝ V (Fin 2)] [Fact (Module.finrank ℝ V = 2)] {p : Fin n → P}
end EuclideanGeometry
open EuclideanGeometry
namespace PolygonExtensionComplexity
theorem planar_hull_formulation {n : ℕ} (hn : 0 < n) (p : Fin n → ℝ²) :
    ∃ m : ℕ, HasExtendedFormulation (convexHull ℝ (Set.range p)) m ∧
      (m : ℝ) ≤ 168 * Real.sqrt (n : ℝ) + 6 := by
  sorry
theorem polygon_extension_complexity_sqrt :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 3 ≤ n → ∀ (p : Fin n → ℝ²),
      IsConvexPolygon p →
      (extensionComplexity (convexHull ℝ (Set.range p)) : ℝ) ≤
        C * Real.sqrt (n : ℝ) := by
  sorry
end PolygonExtensionComplexity
end
/-! Source: PolygonXC.LowerProjection -/
noncomputable section
set_option autoImplicit false
namespace PolygonXC.Lower
lemma subspace_retraction {G : Type} [Fintype G] (S : Submodule ℝ (G → ℝ)) :
    ∃ (m : ℕ) (g : Fin m → ℝ) (T : ℝ → ℝ), 4 * m ≤ (Fintype.card G) ^ 2 ∧
      T 0 = 0 ∧ T 1 = 1 ∧ (∀ x, T x ∈ IntermediateField.adjoin ℚ (Set.range g)) ∧
      ∀ z ∈ S, (fun i ↦ T (z i)) ∈ S := by
  sorry
end PolygonXC.Lower
end
/-! Source: PolygonXC.Lower -/
noncomputable section
set_option autoImplicit false
namespace PolygonXC
namespace Lower
open Polynomial
variable {n r : ℕ}
end Lower
theorem distance_lower_four {n r : ℕ} (t : Fin n → ℝ) (hi : AlgebraicIndependent ℚ t)
    (h : Width (fun i j ↦ (t i - t j) ^ 2) r) : 4 * n ≤ (r + 3) ^ 2 := by
  sorry
end PolygonXC
end
/-! Source: PolygonXC.LowerChain -/
section
set_option autoImplicit false
namespace PolygonXC
theorem chainBound_ge_two {C : ℝ} (h : ChainBound C) : 2 ≤ C := by
  sorry
end PolygonXC
end
/-! Source: PolygonXC.LowerPolygon -/
noncomputable section
set_option autoImplicit false
open scoped EuclideanGeometry
open EuclideanGeometry PolygonExtensionComplexity
namespace PolygonXC
variable {n : ℕ}
theorem polygon_xc_lower_exists (n : ℕ) :
    ∃ p : Fin n → ℝ², IsConvexPolygon p ∧
      4 * n ≤ (extensionComplexity (convexHull ℝ (Set.range p)) + 3) ^ 2 := by
  sorry
end PolygonXC
end
/-! Source: PolygonXC.LowerGeneric -/
noncomputable section
set_option autoImplicit false
open scoped EuclideanGeometry
open PolygonExtensionComplexity
namespace PolygonXC
variable {n m : ℕ}
theorem generic_ef_lower (p : Fin n → ℝ²)
    (hi : AlgebraicIndependent ℚ (fun a : Fin n × Fin 2 ↦ p a.1 a.2))
    (hv : ∀ i, p i ∈ (convexHull ℝ (Set.range p)).extremePoints ℝ)
    (hf : HasExtendedFormulation (convexHull ℝ (Set.range p)) m) :
    8 * n ≤ (m + 3) ^ 2 := by
  sorry
namespace Lower
end Lower
end PolygonXC
end
/-! Source: PolygonXC.LowerPolygonGeneric -/
section
set_option autoImplicit false
open scoped EuclideanGeometry
open EuclideanGeometry PolygonExtensionComplexity
namespace PolygonXC
theorem generic_polygon_ef_lower_exists (n : ℕ) :
    ∃ p : Fin n → ℝ², IsConvexPolygon p ∧
      AlgebraicIndependent ℚ (fun a : Fin n × Fin 2 ↦ p a.1 a.2) ∧
      (∀ i, p i ∈ (convexHull ℝ (Set.range p)).extremePoints ℝ) ∧
      ∀ m, HasExtendedFormulation (convexHull ℝ (Set.range p)) m → 8 * n ≤ (m + 3) ^ 2 := by
  sorry
theorem generic_polygon_xc_lower_exists (n : ℕ) :
    ∃ p : Fin n → ℝ², IsConvexPolygon p ∧
      8 * n ≤ (extensionComplexity (convexHull ℝ (Set.range p)) + 3) ^ 2 := by
  sorry
end PolygonXC
end
/-! Source: PolygonXC.Worst -/
noncomputable section
set_option autoImplicit false
open EuclideanGeometry
open scoped EuclideanGeometry
namespace PolygonExtensionComplexity
theorem worst_bounds {n : ℕ} (hn : 3 ≤ n) :
    Real.sqrt (8 * (n : ℝ)) - 3 ≤ worst n ∧ worst n ≤ 168 * Real.sqrt n + 6 := by
  sorry
theorem square_root_order {n : ℕ} (hn : 3 ≤ n) :
    Real.sqrt n ≤ worst n ∧ worst n ≤ 174 * Real.sqrt n := by
  sorry
end PolygonExtensionComplexity
end
/-! Source: PolygonXC.Strategies -/
noncomputable section
set_option autoImplicit false
open Real
namespace PolygonXC.Dictionary
open StructureCompetition Set
variable {n m j r : ℕ}
theorem menuValue_eq [NeZero m] (A : Fin n → Fin m → ℝ) (r : ℕ) (hj : 1 ≤ j) :
    menuValue A r j = Metric.infDist (columns A) (outputs n m r j) := by
  sorry
theorem menuValue_zero_iff [NeZero m] (A : Fin n → Fin m → ℝ) (r : ℕ) (hj : 1 ≤ j) :
    menuValue A r j = 0 ↔ columns A ∈ outputs n m r j := by
  sorry
theorem normalized [NeZero n] {L : Type} {A : Fin n → L → ℝ}
    (ha : ∀ i l, A i l ≤ 2) (hf : Width A r) :
    ∃ (D : Dict n r) (a : L → Coef r), ∀ l, readout D (a l) = columns A l := by
  sorry
end PolygonXC.Dictionary
end
/-! Source: PolygonXC.Rank -/
noncomputable section
set_option autoImplicit false
namespace PolygonXC
open Module
variable {n m : ℕ}
theorem planar_of_rank {A : Matrix (Fin n) (Fin m) ℝ} (hn : ∀ i l, 0 ≤ A i l)
    (hr : A.rank ≤ 3) : Planar A := by
  sorry
end PolygonXC
end
/-! Source: PolygonXC.Capacity -/
noncomputable section
set_option autoImplicit false
namespace PolygonXC.Dictionary
open StructureCompetition Set
variable {n m j k r : ℕ} {C : ℝ}
theorem tangent_lower [NeZero n] (t : Fin n → ℝ) (ht : AlgebraicIndependent ℚ t)
    (hj : 1 ≤ j) (h : menuValue (tangent t) r j = 0) : 4*n ≤ j*(r+3)^2 := by
  sorry
end PolygonXC.Dictionary
end
/-! Source: PolygonXC.Stability -/
noncomputable section
set_option autoImplicit false
namespace PolygonXC.Dictionary
open StructureCompetition Set
variable {n m j r : ℕ}
theorem robust [NeZero m] (A : Fin n → Fin m → ℝ)
    (ha : ∀ i l, 0 ≤ A i l ∧ A i l ≤ 1) (hr : 1 ≤ r) (hj : 1 ≤ j)
    (hg : 0 < menuValue A r j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B : Fin n → Fin m → ℝ, (∀ i l, |A i l - B i l| ≤ δ) →
      adaptive B r + δ ≤ menuValue B r j ∧
      δ ≤ Gamma (strategy (n := n) (r := r)) (range (columns B)) := by
  sorry
theorem obstruction (n : ℕ) (hn : 0 < n) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ,
      (∀ i l, 0 ≤ A i l ∧ A i l ≤ 1) ∧ A.rank ≤ 3 ∧
      ∀ (r j : ℕ), 1 ≤ r → 1 ≤ j → j * (r+3)^2 < 4*n →
        adaptive A r = 0 ∧ 0 < menuValue A r j ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ B : Fin n → Fin n → ℝ, (∀ i l, |A i l - B i l| ≤ δ) →
          adaptive B r + δ ≤ menuValue B r j ∧
          δ ≤ Gamma (strategy (n := n) (r := r)) (range (columns B)) := by
  sorry
end PolygonXC.Dictionary
end
/-! Source: PolygonXC.Curve -/
noncomputable section
set_option autoImplicit false
namespace PolygonXC.Dictionary
open StructureCompetition Set
variable {n k r j : ℕ} [NeZero n] {C : ℝ} {t : Fin n → ℝ}
theorem compact_curve (t : Fin n → ℝ) : IsCompact (curve t) := by
  sorry
theorem exact_curve (ht : StrictMono t) (hC : 0 < C) (hc : ChainBound C)
    (hj : 1 ≤ j) (hk : n ≤ j*k) (hr : C * Real.sqrt k + 6 ≤ r) :
    curveErr t r j = 0 := by
  sorry
end PolygonXC.Dictionary
end
/-! Source: PolygonXC.Adaptive -/
noncomputable section
set_option autoImplicit false
namespace PolygonXC.Dictionary
open StructureCompetition Set Filter
open scoped Topology
variable {n r j : ℕ} [NeZero n] {t : Fin n → ℝ}
theorem curve_adaptive (ht : StrictMono t) (hr : 1 ≤ r) : curveLimit t r = 0 := by
  sorry
theorem curve_convergence (ht : StrictMono t) (hr : 1 ≤ r) :
    Tendsto (curveErr t r) atTop (𝓝 0) := by
  sorry
theorem curve_positive (ht : StrictMono t) (hi : AlgebraicIndependent ℚ t)
    (hj : 1 ≤ j) (hr : j*(r+3)^2 < 4*n) : 0 < curveErr t r j := by
  sorry
end PolygonXC.Dictionary
end
/-! Source: PolygonXC.One -/
noncomputable section
set_option autoImplicit false
namespace PolygonXC.Dictionary
variable {n j : ℕ} {t : Fin n → ℝ}
theorem width_one_positive [NeZero n] (hn : 2 ≤ n) (ht : StrictMono t) (hj : 1 ≤ j) :
    0 < curveErr t 1 j := by
  sorry
end PolygonXC.Dictionary
end
/-! Source: PolygonXC.LowerMenu -/
noncomputable section
set_option autoImplicit false
namespace PolygonXC.Dictionary
open StructureCompetition
variable {m r j : ℕ}
namespace PairedSupports
end PairedSupports
theorem generic_menu_lower_exists (m : ℕ) (hm : 0 < m) :
    ∃ A : Matrix (Fin (2 * m)) (Fin m) ℝ,
      (∀ i l, 0 ≤ A i l ∧ A i l ≤ 1) ∧ A.rank ≤ 3 ∧
      ∀ r j : ℕ, 1 ≤ j → menuValue A r j = 0 → 8 * m ≤ j * (r + 3) ^ 2 := by
  sorry
theorem generic_necessary [NeZero m] (hj : 1 ≤ j) (h : Universal m r j) :
    8 * m ≤ j * (r + 3) ^ 2 := by
  sorry
theorem generic_obstruction (m : ℕ) (hm : 0 < m) :
    ∃ A : Matrix (Fin (2 * m)) (Fin m) ℝ,
      (∀ i l, 0 ≤ A i l ∧ A i l ≤ 1) ∧ A.rank ≤ 3 ∧
      ∀ r j : ℕ, 1 ≤ r → 1 ≤ j → j * (r + 3) ^ 2 < 8 * m →
        adaptive A r = 0 ∧ 0 < menuValue A r j ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ B : Fin (2 * m) → Fin m → ℝ, (∀ i l, |A i l - B i l| ≤ δ) →
          adaptive B r + δ ≤ menuValue B r j ∧
          δ ≤ Gamma (strategy (n := 2 * m) (r := r)) (Set.range (columns B)) := by
  sorry
end PolygonXC.Dictionary
end
/-! Source: PolygonXC.Competition -/
noncomputable section
set_option autoImplicit false
namespace PolygonXC.Dictionary
open Filter
open scoped Topology
theorem rank_three {m j r : ℕ} [NeZero m] (hj : 1 ≤ j) :
    (∀ k : ℕ, m ≤ j*k → 168 * Real.sqrt k + 5 ≤ r → Universal m r j) ∧
    (Universal m r j → 8*m ≤ j*(r+3)^2) := by
  sorry
theorem curve_profile (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    ∃ t : Fin n → ℝ, StrictMono t ∧ AlgebraicIndependent ℚ t ∧
      IsCompact (curve t) ∧
      (∀ r : ℕ, 1 ≤ r → curveLimit t r = 0 ∧ Tendsto (curveErr t r) atTop (𝓝 0)) ∧
      (∀ j : ℕ, 1 ≤ j → 0 < curveErr t 1 j) ∧
      (∀ r j : ℕ, 1 ≤ j → j*(r+3)^2 < 4*n → 0 < curveErr t r j) ∧
      (∀ r j k : ℕ, 1 ≤ j → n ≤ j*k → 84 * Real.sqrt k + 6 ≤ r → curveErr t r j = 0) := by
  sorry
end PolygonXC.Dictionary
end
/-! Source: PolygonXC.Two -/
noncomputable section
set_option autoImplicit false
namespace PolygonXC.Dictionary
variable {n : ℕ} {t : Fin n → ℝ}
theorem width_two_positive [NeZero n] (hn : 3 ≤ n) {t : Fin n → ℝ} (ht : StrictMono t)
    {j : ℕ} (hj : 1 ≤ j) : 0 < curveErr t 2 j := by
  sorry
end PolygonXC.Dictionary
end
/-! Source: PolygonXC.Bernstein -/
noncomputable section
set_option autoImplicit false
namespace PolygonXC.Dictionary
open StructureCompetition Set
variable {n r : ℕ} [NeZero n] {t : Fin n → ℝ}
theorem adjacent_dictionary (a b : ℝ) (hab : a < b)
    (he : ∀ i, t i ≤ a ∨ b ≤ t i) (hr : 3 ≤ r) :
    ∃ D : Dict n r, ∀ u ∈ Icc a b, sweep t u ∈ strategy D := by
  sorry
theorem width_three_exact (hn : 2 ≤ n) (ht : StrictMono t)
    (hr : 3 ≤ r) {j : ℕ} (hj : n-1 ≤ j) : curveErr t r j = 0 := by
  sorry
end PolygonXC.Dictionary
end
/-! Source: PolygonXC.Threshold -/
noncomputable section
set_option autoImplicit false
namespace PolygonXC.Dictionary
open StructureCompetition Set Filter
open scoped Topology
variable {n r : ℕ} [NeZero n] {t : Fin n → ℝ}
theorem exact_threshold (hn : 2 ≤ n) (ht : StrictMono t) (hr : 1 ≤ r) :
    curveLimit t r = 0 ∧ Tendsto (curveErr t r) atTop (𝓝 0) ∧
      ((∃ j : ℕ, 1 ≤ j ∧ curveErr t r j = 0) ↔ min n 3 ≤ r) ∧
      (∀ j : ℕ, n-1 ≤ j → min n 3 ≤ r → curveErr t r j = 0) ∧
      (∀ j : ℕ, 1 ≤ j → r < min n 3 → 0 < curveErr t r j) := by
  sorry
end PolygonXC.Dictionary
end
