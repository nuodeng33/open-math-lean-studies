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
/- The bounded formulation below generalizes the planar predicate of the
Formal Conjectures Authors. The remaining statements come from the FixedXC
preprint of Minrui Xu and its PolygonXC and StructureCompetition dependencies. -/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Asymptotics.Basic
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Power savings for nonnegative rank and extension complexity in fixed dimension

For every fixed rank bound, a single nonnegative dictionary suffices for all
columns, with width growing strictly slower than the number of rows.
The exponent is uniform over the matrices. Applying this estimate to affine
tests yields bounded lifts for real polytopes with a power saving in either
the number of vertices or the number of relative facets. The uniform
quantifiers are written out in `FixedXC.sublinear_projection`.

The square-root and square-root times logarithm estimates below have
additional hypotheses. A general square-root estimate in higher dimensions
remains open. The dictionary results use the supremum norm and allow a target
to choose among finitely many normalized dictionaries. No computational
complexity or bit-size estimate is asserted.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section

/-! ## Matrices, bounded formulations and relative facets -/
namespace PolygonXC
/-- A single nonnegative matrix of width `r` generates each column using nonnegative coefficients. -/
def Width {I J : Type} (M : I → J → ℝ) (r : ℕ) : Prop :=
  ∃ U : I → Fin r → ℝ, (∀ i k, 0 ≤ U i k) ∧
    ∀ j, ∃ c : Fin r → ℝ, (∀ k, 0 ≤ c k) ∧ ∀ i, M i j = ∑ k, U i k * c k
end PolygonXC

namespace FixedXC
open PolygonXC
open scoped Matrix
variable {d n r : ℕ}
/-- Euclidean space of dimension `d` over the reals. -/
abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)
/-- An exact linear image of a nonempty bounded system with `m` inequalities and any number of equalities. -/
def HasExtendedFormulation (P : Set (Point d)) (m : ℕ) : Prop :=
  ∃ (l k : ℕ) (A : Matrix (Fin m) (Fin l) ℝ) (b : Fin m → ℝ)
    (E : Matrix (Fin k) (Fin l) ℝ) (c : Fin k → ℝ)
    (π : (Fin l → ℝ) →ₗ[ℝ] Point d),
    let Q : Set (Fin l → ℝ) := {z | A *ᵥ z ≤ b ∧ E *ᵥ z = c}
    Q.Nonempty ∧ Bornology.IsBounded Q ∧ π '' Q = P
/-- The infimum of inequality counts. For a nonempty polytope the minimum is attained. -/
def extensionComplexity (P : Set (Point d)) : ℕ :=
  sInf {m : ℕ | HasExtendedFormulation P m}
/-- The given affine subspace and list of nonnegative slacks cut out precisely `P`. -/
def Presented (P : Set (Point d)) (S : AffineSubspace ℝ (Point d))
    (f : Fin n → Point d →ₗ[ℝ] ℝ) (b : Fin n → ℝ) : Prop :=
  ∀ x, x ∈ P ↔ x ∈ S ∧ ∀ i, 0 ≤ f i x + b i
/-- A nonempty maximal proper exposed face, relative to the affine hull of the polytope. -/
structure IsFacet (P F : Set (Point d)) : Prop where
  nonempty : F.Nonempty
  exposed : IsExposed ℝ P F
  proper : F ⊂ P
  maximal : ∀ G, IsExposed ℝ P G → G ⊂ P → F ⊆ G → G ⊆ F
/-- The set of distinct relative facets of `P`. -/
def facetSet (P : Set (Point d)) : Set (Set (Point d)) := {F | IsFacet P F}
/-- Number of relative facets, counted as sets of points. -/
def facetCount (P : Set (Point d)) : ℕ := (facetSet P).ncard
/-- A bounded polytope with at most `m` relative facets maps linearly onto `P`. Its vertices are listed exactly once. -/
def HasGeometricExtension (P : Set (Point d)) (m : ℕ) : Prop :=
  ∃ (l t : ℕ) (p : Fin t → Point l) (π : Point l →ₗ[ℝ] Point d),
    0 < t ∧ Function.Injective p ∧
    (convexHull ℝ (Set.range p)).extremePoints ℝ = Set.range p ∧
    facetCount (convexHull ℝ (Set.range p)) ≤ m ∧
    π '' convexHull ℝ (Set.range p) = P
/-- Supremum of the costs of hulls of lists of `n` points in dimension `d`, allowing repetitions. -/
def worst (d n : ℕ) : ℕ :=
  sSup (Set.range fun p : Fin n → Point d ↦ extensionComplexity (convexHull ℝ (Set.range p)))
/-- All costs of bounded nonempty polyhedra presented by `n` inequalities and free affine equations. -/
def facetCosts (d n : ℕ) : Set ℕ :=
  {v | ∃ (P : Set (Point d)) (S : AffineSubspace ℝ (Point d))
      (f : Fin n → Point d →ₗ[ℝ] ℝ) (b : Fin n → ℝ),
      P.Nonempty ∧ Bornology.IsBounded P ∧ Presented P S f b ∧ extensionComplexity P = v}
/-- Supremum of the costs for this inequality budget. -/
def worstFacets (d n : ℕ) : ℕ := sSup (facetCosts d n)
/-- Infimum of widths of nonnegative factorizations over the reals. -/
def nonnegativeRank {J : Type} (A : Matrix (Fin n) J ℝ) : ℕ :=
  sInf {m | Width A m}
/-- Nonnegative ranks with `n` rows, any finite number of columns and ordinary rank at most `r`. -/
def rankCosts (r n : ℕ) : Set ℕ :=
  {v | ∃ (l : ℕ) (A : Matrix (Fin n) (Fin l) ℝ),
    (∀ i j, 0 ≤ A i j) ∧ A.rank ≤ r ∧ nonnegativeRank A = v}
/-- Supremum of the attainable nonnegative ranks for these parameters. -/
def worstRank (r n : ℕ) := sSup (rankCosts r n)
end FixedXC

/-! ## The geometric form of sublinearity -/
namespace FixedXC
variable {d m : ℕ} {P : Set (Point d)}
/-- One threshold works for every list of generators of size `n` or every input with at most `n` relative facets. -/
theorem sublinear_projection (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t : ℕ, 0 < t → ∀ p : Fin t → EuclideanSpace ℝ (Fin d),
      t = n ∨ facetCount (convexHull ℝ (Set.range p)) ≤ n →
      ∃ (l u : ℕ) (q : Fin u → EuclideanSpace ℝ (Fin l))
        (π : EuclideanSpace ℝ (Fin l) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)),
        0 < u ∧ Function.Injective q ∧
        (convexHull ℝ (Set.range q)).extremePoints ℝ = Set.range q ∧
        (facetCount (convexHull ℝ (Set.range q)) : ℝ) < ε * n ∧
        π '' convexHull ℝ (Set.range q) = convexHull ℝ (Set.range p) := by sorry
/-- A geometric lift and a bounded formulation have equivalent upper budgets. -/
theorem geometric_extension_iff :
    HasGeometricExtension P m ↔ ∃ k ≤ m, HasExtendedFormulation P k := by sorry
/-- Counting distinct relative facets gives the same set of costs as counting inequalities. -/
theorem facetCosts_eq_geometric (d n : ℕ) :
    facetCosts d n = {v | ∃ (t : ℕ) (p : Fin t → Point d), 0 < t ∧
      facetCount (convexHull ℝ (Set.range p)) ≤ n ∧
      extensionComplexity (convexHull ℝ (Set.range p)) = v} := by sorry
variable {n : ℕ}
/-- An injectively listed full-dimensional polytope realizes the displayed lower bound with exactly `n` vertices. -/
theorem full_dimensional_lower (hd : 2 ≤ d) (hn : d+1 ≤ n) :
    ∃ p : Fin n → Point d, Function.Injective p ∧
      affineSpan ℝ (convexHull ℝ (Set.range p)) = ⊤ ∧
      (convexHull ℝ (Set.range p)).extremePoints ℝ = Set.range p ∧
      4 * (d * n) ≤ (extensionComplexity (convexHull ℝ (Set.range p)) + d + 1) ^ 2 := by sorry
end FixedXC

/-! ## Explicit parameters for the two uniform estimates

The direct proof uses a finite threshold. The recursive construction
reuses the same thinning bound at each level and gives a fixed positive gain.
The following formulas specify both constants completely.
-/
namespace FixedXC.Ramsey
/-- A recursively defined upper bound for the size needed for a homogeneous sublist of size `n` with `c` colors. -/
def bound (n c : ℕ) : ℕ → ℕ
  | 0 => n
  | 1 => c * n
  | k+2 =>
    let t := bound n c (k+1)
    (c ^ (t ^ (k+1)) + 1) ^ t
end FixedXC.Ramsey
namespace FixedXC.Thinning
/-- Boolean sign and comparison data for each restriction to at most `r` coordinates. -/
abbrev Palette (r : ℕ) :=
  (j : Fin (r+1)) → (Fin j.val → Fin r) →
    (Bool × Bool) × (Fin j.val → Fin j.val → Bool)
end FixedXC.Thinning
namespace FixedXC
open Thinning
/-- Ramsey size for extracting `m` rows together with the required anchor rows. -/
def pooledBound (r m : ℕ) : ℕ :=
  Ramsey.bound (r+m+2*r+(r+2)) (Fintype.card (Palette r)) (r+2)
/-- Block multiplier for the direct construction at rank `r` and compression factor `s`. -/
def mult (r s : ℕ) : ℕ :=
  s * ((r+1)^r * (r*r*(1 + ((1+r)+(1+r)))) + r*(1+r)) + 1
/-- Side length of the square array of selected rows. -/
def side (r s : ℕ) := mult r s ^ (r+1)
/-- A rank-dependent multiplicative separation parameter. -/
def jump (r : ℕ) : ℕ := 2*(r+1)*(r+1)
/-- Spacing used when thinning a rapidly separated sequence. -/
def stride (r : ℕ) := jump r * jump r + 1
/-- Number of sampled rows requested at reduced rank `r`. -/
def sampleSize (r s : ℕ) := side r s * (side r s + 2) * stride r
/-- Total row budget over all possible reduced ranks from zero through `r`. -/
def request (r s : ℕ) := ∑ k : Fin (r+1), sampleSize k.val s
/-- Explicit row threshold for compression by a factor of `s` at rank at most `r`. -/
def threshold (r s : ℕ) := 2*s * pooledBound r (request r (2*s))
namespace Power
/-- A list of row indices and a choice of at most `r` coordinate indices. -/
abbrev Chart (r m n : ℕ) :=
  (Fin (r+m+2*r) → Fin n) × (Σ j : Fin (r+1), Fin j.val → Fin r)
/-- Pigeonhole bound to obtain `m` buckets with separation parameter `d`. -/
def bucketFactor (r m d : ℕ) : ℕ :=
  let l := m*(d+2)
  let N := pooledBound r l + 1
  N * (N * Fintype.card (Chart r l N) + 1)
/-- Number of bands used to select `t` separated groups at rank `r`. -/
def bandCount (r t : ℕ) := (2^(r*r) * t) * (r*r+1)
/-- Slots required when each selected band has two guard positions. -/
def slots (r t : ℕ) := bandCount r t * (1+2)
/-- Size multiplier for one split into `t` groups at rank `r`. -/
def splitFactor (r t : ℕ) := bucketFactor r (slots r t) (jump r * jump r)
/-- Factor bounding the number of routing choices at one level. -/
def rate (t h : ℕ) := (t+1)*(t+1)*((1+h)*(1+h)+1)
/-- One-level size multiplier including the cost of peeling off blocks. -/
def source (r t : ℕ) := 4 * (splitFactor r t * rate t r)
/-- Branching number chosen for the separating family of linear maps. -/
def lineArity (r : ℕ) := (8 * (r*r+1)^2 * (r*r))^2
/-- Size multiplier used at every level for the given rank. -/
def multiplier (r : ℕ) := source r (lineArity r)
/-- Integer at least two whose power of two dominates `D`. -/
def denom (D : ℕ) : ℕ := max 2 (Nat.clog 2 D)
end Power
open Power
/-- Saving in the exponent, the reciprocal of the binary logarithm rounded up and bounded below by two. -/
def gain (r : ℕ) := 1 / (denom (multiplier r) : ℝ)
/-- The saving is strictly positive at every fixed rank. -/
theorem gain_pos (r : ℕ) : 0 < gain r := by sorry
/-- The saving is at most one half. -/
theorem gain_le_half (r : ℕ) : gain r ≤ 1/2 := by sorry
end FixedXC

/-! ## Uniform power bounds and direct sublinear estimates -/
namespace FixedXC
open Filter Asymptotics
variable {n d r : ℕ}
/-- For any column index type, one nonnegative left factor suffices for all columns, with exact matrix equality. -/
theorem power_factorization {J : Type} (hn : 0 < n) (A : Matrix (Fin n) J ℝ)
    (hnn : ∀ i j, 0 ≤ A i j) (hr : A.rank ≤ r) :
    ∃ m : ℕ, (m : ℝ) ≤ 2 * (n : ℝ) ^ (1 - gain r) ∧
      ∃ (U : Matrix (Fin n) (Fin m) ℝ) (V : Matrix (Fin m) J ℝ),
        (∀ i k, 0 ≤ U i k) ∧ (∀ k j, 0 ≤ V k j) ∧ A = U * V := by sorry
/-- A power bound on the number of inequalities in a lift of a nonempty finite hull. -/
theorem power_vertices (hn : 0 < n) (p : Fin n → Point d) :
    ∃ m : ℕ, (m : ℝ) ≤ 2 * (n : ℝ) ^ (1 - gain (d+1)) ∧
      HasExtendedFormulation (convexHull ℝ (Set.range p)) m := by sorry
/-- The input may instead be a bounded nonempty set given by equations and `n` affine inequalities. -/
theorem power_facets (hn : 0 < n)
    {P : Set (Point d)} {S : AffineSubspace ℝ (Point d)}
    {f : Fin n → Point d →ₗ[ℝ] ℝ} {b : Fin n → ℝ} (hne : P.Nonempty)
    (hb : Bornology.IsBounded P) (hp : Presented P S f b) :
    ∃ m : ℕ, (m : ℝ) ≤ 2 * (n : ℝ) ^ (1 - gain (d+1)) ∧ HasExtendedFormulation P m := by sorry
/-- One positive exponent saving applies simultaneously to both polytope budgets and the rank bound. -/
theorem fixed_dimension_power (d : ℕ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/2 ∧ ∀ n : ℕ, 0 < n →
      (worst d n : ℝ) ≤ 2 * (n : ℝ) ^ (1 - η) ∧
      (worstFacets d n : ℝ) ≤ 2 * (n : ℝ) ^ (1 - η) ∧
      (worstRank (d+1) n : ℝ) ≤ 2 * (n : ℝ) ^ (1 - η) := by sorry
section
variable {t : ℕ}
/-- An exact linear projection with a bound on actual output facets in terms of the input list length. -/
theorem power_vertex_projection (p : Fin t → Point d) (ht : 0 < t) :
    ∃ (l u : ℕ) (q : Fin u → Point l) (π : Point l →ₗ[ℝ] Point d),
      0 < u ∧ Function.Injective q ∧
      (convexHull ℝ (Set.range q)).extremePoints ℝ = Set.range q ∧
      (facetCount (convexHull ℝ (Set.range q)) : ℝ) ≤
        2 * (t : ℝ) ^ (1 - gain (d+1)) ∧
      π '' convexHull ℝ (Set.range q) = convexHull ℝ (Set.range p) := by sorry
/-- The same power saving measured against the number of distinct input facets. -/
theorem power_geometric_projection (p : Fin t → Point d) (ht : 0 < t) :
    ∃ (l u : ℕ) (q : Fin u → Point l) (π : Point l →ₗ[ℝ] Point d),
      0 < u ∧ Function.Injective q ∧
      (convexHull ℝ (Set.range q)).extremePoints ℝ = Set.range q ∧
      (facetCount (convexHull ℝ (Set.range q)) : ℝ) ≤
        2 * (facetCount (convexHull ℝ (Set.range p)) : ℝ) ^ (1 - gain (d+1)) ∧
      π '' convexHull ℝ (Set.range q) = convexHull ℝ (Set.range p) := by sorry
end
/-- The direct construction gives a lift with at most one inequality per `s` listed points beyond an explicit threshold. -/
theorem bounded_extensions (d s : ℕ) :
    ∀ n : ℕ, threshold (d+1) s + 1 ≤ n → ∀ p : Fin n → Point d,
      ∃ m : ℕ, s*m ≤ n ∧ HasExtendedFormulation (convexHull ℝ (Set.range p)) m := by sorry
/-- The direct construction also applies to a finite inequality description with arbitrary affine equations. -/
theorem bounded_extensions_of_inequalities (d s : ℕ) :
    ∀ n : ℕ, threshold (d+1) s ≤ n →
    ∀ (P : Set (Point d)) (S : AffineSubspace ℝ (Point d))
      (f : Fin n → Point d →ₗ[ℝ] ℝ) (b : Fin n → ℝ),
      P.Nonempty → Bornology.IsBounded P → Presented P S f b →
      ∃ m : ℕ, s * m ≤ n ∧ HasExtendedFormulation P m := by sorry
/-- At each fixed rank any prescribed integer compression factor is available uniformly for sufficiently many rows. -/
theorem exact_nonnegative_factorizations (r s : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (J : Type) (A : Matrix (Fin n) J ℝ),
    (∀ i j, 0 ≤ A i j) → A.rank ≤ r →
      ∃ m : ℕ, s * m ≤ n ∧ ∃ (U : Matrix (Fin n) (Fin m) ℝ) (V : Matrix (Fin m) J ℝ),
        (∀ i k, 0 ≤ U i k) ∧ (∀ k j, 0 ≤ V k j) ∧ A = U * V := by sorry
/-- The worst cost for a list of points is little-oh of its length in fixed dimension. -/
theorem sublinear_extensions (d : ℕ) :
    (fun n ↦ (worst d n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ)) := by sorry
/-- The worst cost for bounded polyhedra is little-oh of the inequality budget. -/
theorem sublinear_facets (d : ℕ) :
    (fun n ↦ (worstFacets d n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ)) := by sorry
/-- The worst nonnegative rank at fixed ordinary rank is little-oh of the row count. -/
theorem sublinear_factorizations (r : ℕ) :
    (fun n ↦ (worstRank r n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ)) := by sorry
/-- Worst-case extension complexity has a square-root lower bound and sublinear growth in each dimension at least two. -/
theorem fixed_dimension_bounds (d : ℕ) (hd : 2 ≤ d) :
    (∀ n : ℕ, d+1 ≤ n → 2 * Real.sqrt ((d : ℝ) * n) - d - 1 ≤ worst d n) ∧
    (fun n ↦ (worst d n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ)) := by sorry
/-- Explicit lower and upper bounds for the worst case in the vertex model. -/
theorem fixed_dimension_range (hd : 2 ≤ d) (hn : d+1 ≤ n) :
    2 * Real.sqrt ((d : ℝ) * n) - d - 1 ≤ worst d n ∧
    (worst d n : ℝ) ≤ 2 * (n : ℝ) ^ (1 - gain (d+1)) := by sorry
end FixedXC
namespace FixedXC
variable {d n : ℕ}
/-- The corresponding rank extremum has the same square-root obstruction. -/
theorem worstRank_lower (hd : 2 ≤ d) (hn : d+1 ≤ n) :
    4 * (d * n) ≤ (worstRank (d+1) n + d + 1) ^ 2 := by sorry
end FixedXC
/-! ## Spatial bounds with additional hypotheses

Rows in homogeneous coordinates give a common language for the geometric
tests. All test coefficients in these signed models may have either sign.
-/
namespace FixedXC
variable {r d n : ℕ}
/-- A real row with `r` entries. -/
abbrev Row (r : ℕ) := Fin r → ℝ
/-- Pairing of a row with a coefficient vector. -/
def eval (u c : Row r) := ∑ j, u j * c j
/-- An affine functional nonnegative on every listed point. -/
abbrev Test (p : Fin n → Point d) :=
  {a : (Point d →ₗ[ℝ] ℝ) × ℝ // ∀ i, 0 ≤ a.1 (p i) + a.2}
/-- Values of a single valid affine test on the list. -/
def testColumn (p : Fin n → Point d) (i : Fin n) (j : Test p) : ℝ :=
  j.val.1 (p i) + j.val.2
end FixedXC
namespace FixedXC.Spatial
open Module
variable {n d : ℕ} {T : Type}
/-- Adjoin a leading coordinate equal to one to each point. -/
def homogenize (p : Fin n → Point d) (i : Fin n) : Row (d+1) :=
  Fin.cons 1 (fun a ↦ p i a)
/-- Every valid test splits into nonnegative summands on fixed quotients of dimension at most three. -/
def QuotientCover [Fintype T] (p : Fin n → Point d)
    (K : T → Submodule ℝ (Row (d+1))) : Prop :=
  (∀ t, finrank ℝ (Row (d+1) ⧸ K t) ≤ 3) ∧
  ∀ j : Test p, ∃ f : T → Row (d+1) →ₗ[ℝ] ℝ,
    (∀ t, K t ≤ LinearMap.ker (f t)) ∧ (∀ t i, 0 ≤ f t (homogenize p i)) ∧
      ∀ i, testColumn p i j = ∑ t, f t (homogenize p i)
/-- A fixed finite family of low-dimensional quotients gives a square-root bound per quotient. -/
theorem cover_bound [Fintype T] (hn : 0 < n) (p : Fin n → Point d)
    (K : T → Submodule ℝ (Row (d+1))) (h : QuotientCover p K) :
    ∃ r : ℕ, (r : ℝ) ≤ Fintype.card T * (168 * Real.sqrt n + 5) ∧
      FixedXC.HasExtendedFormulation (convexHull ℝ (Set.range p)) r := by sorry
end FixedXC.Spatial
namespace FixedXC.Spatial
open Module
variable {m n d : ℕ} {T : Type} {p : Fin n → Point d}
    {S : AffineSubspace ℝ (Point d)} {f : Fin m → Point d →ₗ[ℝ] ℝ} {b : Fin m → ℝ}
/-- Each defining hyperplane contains one of a fixed finite family of nonempty affine centers of codimension at most three. -/
theorem centre_bound [Fintype T] (hn : 0 < n) (h : Presented (convexHull ℝ (Set.range p)) S f b)
    (K : T → AffineSubspace ℝ (Point d)) (hk : ∀ t, (K t : Set (Point d)).Nonempty)
    (hd : ∀ t, d ≤ finrank ℝ (K t).direction + 3)
    (hit : ∀ j, ∃ t, ∀ x ∈ K t, f j x + b j = 0) :
    ∃ r : ℕ, (r : ℝ) ≤ Fintype.card T * (168 * Real.sqrt n + 5) ∧
      HasExtendedFormulation (convexHull ℝ (Set.range p)) r := by sorry
end FixedXC.Spatial
namespace FixedXC.Spatial
variable {n d : ℕ} {σ : ℝ}
/-- The four given rows assembled into a square matrix in the stated order. -/
def mat (a b c d : Row 4) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![a,b,c,d]
/-- Oriented determinant of four rows. -/
def det4 (a b c d : Row 4) : ℝ := (mat a b c d).det
/-- All increasing four-row determinants become strictly positive after scaling by the same `σ`. -/
def Ordered (P : Fin n → Row 4) (σ : ℝ) : Prop :=
  ∀ a b c d, a < b → b < c → c < d → 0 < σ * det4 (P a) (P b) (P c) (P d)
/-- A square-root bound for strictly oriented lists in dimension three. -/
theorem ordered_bound (hn : 4 ≤ n) (p : Fin n → Point 3) (ho : Ordered (homogenize p) σ) :
    (FixedXC.extensionComplexity (convexHull ℝ (Set.range p)) : ℝ) ≤ 336 * Real.sqrt n + 10 := by sorry
/-- The three coordinates of the cubic moment curve. -/
def moment (t : ℝ) : Point 3 := WithLp.toLp 2 (fun j ↦ t^(j.val+1))
/-- Increasing samples on the cubic moment curve satisfy the spatial square-root bound. -/
theorem moment_bound (hn : 4 ≤ n) {t : Fin n → ℝ} (ht : StrictMono t) :
    (extensionComplexity (convexHull ℝ (Set.range (moment ∘ t))) : ℝ) ≤
      336 * Real.sqrt n + 10 := by sorry
/-- All increasing maximal minors have one weak sign, permitting degeneracies. -/
def WeakOrder (P : Fin n → Row (d+1)) : Prop :=
  (∀ e : Fin (d+1) ↪o Fin n, 0 ≤ (Matrix.of (P ∘ e)).det) ∨
  (∀ e : Fin (d+1) ↪o Fin n, (Matrix.of (P ∘ e)).det ≤ 0)
/-- The oriented estimate also covers lists with zero determinants. -/
theorem weak_bound (hn : 0 < n) (p : Fin n → Point 3) (h : WeakOrder (homogenize p)) :
    (extensionComplexity (convexHull ℝ (Set.range p)) : ℝ) ≤ 336 * Real.sqrt ↑(n-1) + 10 := by sorry
/-- In odd dimension the weak orientation hypothesis permits the gain at rank `d`. -/
theorem weak_odd_bound (odd : Odd d) (hn : 2 ≤ n)
    (p : Fin n → Point d) (h : WeakOrder (homogenize p)) :
    (extensionComplexity (convexHull ℝ (Set.range p)) : ℝ) ≤
      4 * ((n-1 : ℕ) : ℝ) ^ (1 - gain d) := by sorry
/-- Determinant with the candidate row inserted in front of a chosen increasing interior tuple. -/
def frontDet (P : Fin n → Row (d+1)) (e : Fin d ↪o Fin n) (i : Fin n) :=
  (Matrix.of (P ∘ (Fin.cons i e : Fin (d+1) → Fin n))).det
/-- The determinants testing the tuple against all other rows have one weak sign. -/
def SupportingRows (P : Fin n → Row (d+1)) (e : Fin d ↪o Fin n) :=
  (∀ i, 0 ≤ frontDet P e i) ∨ (∀ i, frontDet P e i ≤ 0)
/-- For each supporting tuple between the ends, at least one endpoint determinant vanishes. -/
def EndSigns (P : Fin n → Row (d+1)) (l u : Fin n) : Prop :=
  ∀ e : Fin d ↪o Fin n, (∀ j, l < e j) → (∀ j, e j < u) →
    SupportingRows P e → frontDet P e l * frontDet P e u ≤ 0
/-- A linear form on the real row space. -/
abbrev TestForm (r : ℕ) := Row r →ₗ[ℝ] ℝ
/-- Every nonnegative test splits into two tests nonnegative on the list, each vanishing at its assigned endpoint. -/
def SplitsAt (P : Fin n → Row (d+1)) (l u : Fin n) : Prop :=
  ∀ f : TestForm (d+1), (∀ i, 0 ≤ f (P i)) →
    ∃ g h : TestForm (d+1), g (P l) = 0 ∧ h (P u) = 0 ∧
      (∀ i, 0 ≤ g (P i)) ∧ (∀ i, 0 ≤ h (P i)) ∧ f = g + h
section
variable {P : Fin n → Row (d+1)} {l u : Fin n}
/-- At full span the determinant criterion characterizes splitting at the two extremal indices. -/
theorem split_iff_signs (hl : l.val = 0) (hu : u.val+1 = n)
    (ht : Submodule.span ℝ (Set.range P) = ⊤) :
    SplitsAt P l u ↔ EndSigns P l u := by sorry
end
end FixedXC.Spatial

/-! ## Covers by ordered charts and additive slack decompositions -/
namespace FixedXC.Spatial
variable {n t d : ℕ} {J : Type}
/-- A cover by `t` row lists, each with freely chosen weakly ordered four-coordinate rows representing all columns. -/
def WeakCharts (M : Fin n → J → ℝ) (t : ℕ) : Prop :=
  ∃ (k : Fin t → ℕ) (e : ∀ a, Fin (k a) → Fin n),
    Function.Surjective (fun x : Σ a, Fin (k a) => e x.1 x.2) ∧
    ∀ a, ∃ Q : Fin (k a) → Row 4, WeakOrder Q ∧
      ∀ j : J, ∃ c, ∀ i, M (e a i) j = eval (Q i) c
/-- A chart cover yields an extension with a bound depending on the product of the list length and chart count. -/
theorem charts_extension (hn : 0 < n) (p : Fin n → Point d) (h : WeakCharts (testColumn p) t) :
    ∃ r : ℕ, (r : ℝ) ≤ 337 * Real.sqrt (t * (n : ℝ)) ∧
      HasExtendedFormulation (convexHull ℝ (Set.range p)) r := by sorry
/-- A signed four-coordinate realization satisfying the endpoint sign condition whenever endpoints exist. -/
def EndModel (M : Fin n → J → ℝ) : Prop :=
  ∃ Q : Fin n → Row 4, (∀ l u : Fin n, l.val = 0 → u.val+1 = n → EndSigns Q l u) ∧
    ∀ j : J, ∃ c, ∀ i, M i j = eval (Q i) c
/-- A cover by `t` endpoint models. Rows may be repeated, reordered or used in several charts. -/
def EndCharts (M : Fin n → J → ℝ) (t : ℕ) : Prop :=
  ∃ (k : Fin t → ℕ) (e : ∀ a, Fin (k a) → Fin n),
    Function.Surjective (fun x : Σ a, Fin (k a) => e x.1 x.2) ∧
    ∀ a, EndModel (M ∘ e a)
end FixedXC.Spatial
namespace FixedXC.Spatial
open PolygonXC
variable {n m d q : ℕ} {I J T : Type}
/-- A nonnegative block supported on a listed set of rows admitting a weakly ordered signed four-coordinate model. -/
def RowPiece (M : I → J → ℝ) (t : ℕ) : Prop :=
  ∃ (e : Fin t → I) (Q : Fin t → Row 4), (∀ i, i ∉ Set.range e → ∀ j, M i j = 0) ∧
    WeakOrder Q ∧ (∀ i j, 0 ≤ M (e i) j) ∧ ∀ j, ∃ c, ∀ i, M (e i) j = eval (Q i) c
/-- A block satisfying the row condition in its original or its transposed orientation. -/
def WeakPiece (M : I → J → ℝ) (t : ℕ) : Prop :=
  RowPiece M t ∨ RowPiece (Function.swap M) t
/-- The better of the row-count and weak orientation estimates. -/
def pieceCost (t : ℕ) : ℝ := min (t : ℝ) (336 * Real.sqrt ↑(t-1) + 10)
/-- A slack matrix may be the sum of independently oriented blocks and a residual of known width. -/
theorem rectangle_extension {p : Fin n → Point d}
    {S : AffineSubspace ℝ (Point d)} {f : Fin m → Point d →ₗ[ℝ] ℝ} {b : Fin m → ℝ}
    (hn : 0 < n) (hp : Presented (convexHull ℝ (Set.range p)) S f b)
    (s : Finset T) (A : T → Fin n → Fin m → ℝ) (size : T → ℕ)
    (h : ∀ a ∈ s, WeakPiece (A a) (size a)) (D : Fin n → Fin m → ℝ) (hd : Width D q)
    (he : ∀ i j, f j (p i) + b j = D i j + ∑ a ∈ s, A a i j) :
    ∃ r : ℕ, (r : ℝ) ≤ q + ∑ a ∈ s, pieceCost (size a) ∧
      HasExtendedFormulation (convexHull ℝ (Set.range p)) r := by sorry
end FixedXC.Spatial

/-! ## Limits of the chart construction

When several modules are combined into a single statement file, Lean can
share the proof that the numeral 2 is at least two across unrelated
definitions. The four explicit instances below retain the original local
proof names and proof terms. Each is proved directly by the natural-number
instance. The parameters of the Euclidean norm and the coefficient bound
remain exactly 2. -/
namespace FixedXC.Spatial.Prism
/-- Numeral instance for the original point definition. -/
theorem point._proof_1 : Nat.AtLeastTwo (1 + 1) :=
  @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)
/-- Five base indices on each of two levels. -/
abbrev Index := Fin 5 × Fin 2
/-- A vertex of the prism over five points of a parabola. -/
def point (i : Index) : Point 3 :=
  WithLp.toLp
    (@OfNat.ofNat ENNReal (nat_lit 2)
      (@instOfNatAtLeastTwo ENNReal (nat_lit 2) _ point._proof_1))
    ![(i.1.val : ℝ),(i.1.val : ℝ)^2,(i.2.val : ℝ)]
/-- The convex hull of the ten prism vertices. -/
def body := convexHull ℝ (Set.range point)
/-- The prism has a ten-point presentation whose least weak chart count is two. -/
theorem exact_two :
    ∃ p : Fin 10 → Point 3, convexHull ℝ (Set.range p) = body ∧
      IsLeast {s | WeakCharts (testColumn p) s} 2 := by sorry
variable {n : ℕ} {l u : Fin n} {p : Fin n → Point 3}
/-- No ordering of any generating list for the prism permits the two-endpoint split. -/
theorem no_split (hp : convexHull ℝ (Set.range p) = body)
    (hl : l.val = 0) (hu : u.val+1 = n) : ¬ SplitsAt (homogenize p) l u := by sorry
end FixedXC.Spatial.Prism
namespace FixedXC.Spatial.Grid
/-- Numeral instance for the original point definition. -/
theorem point._proof_1 : Nat.AtLeastTwo (1 + 1) :=
  @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)
variable {n t N k : ℕ}
/-- The square grid of side `N`. -/
abbrev Index (N : ℕ) := Fin N × Fin N
/-- Lift each grid point to the paraboloid of squared Euclidean norm. -/
def point (p : Index N) : Point 3 :=
  WithLp.toLp
    (@OfNat.ofNat ENNReal (nat_lit 2)
      (@instOfNatAtLeastTwo ENNReal (nat_lit 2) _ point._proof_1))
    ![(p.1.val : ℝ),(p.2.val : ℝ),(p.1.val : ℝ)^2+(p.2.val : ℝ)^2]
/-- Convex hull of the lifted grid. -/
def body (N : ℕ) := convexHull ℝ (Set.range (@point N))
/-- The unrestricted lift needs at most four times the rounded-up binary logarithm of the side length. -/
theorem grid_upper (e : Fin (N*N) ≃ Index N) (hN : 2 ≤ N) :
    HasExtendedFormulation (convexHull ℝ (Set.range (point ∘ e))) (4*Nat.clog 2 N) := by sorry
/-- For side length two to the power `k`, the unrestricted complexity grows linearly in `k` while the endpoint chart count grows exponentially. -/
theorem separation_full (hk : 2 ≤ k) :
    let P := body (2^k)
    affineSpan ℝ P = ⊤ ∧ (P.extremePoints ℝ).ncard = 4^k ∧
    2*k ≤ extensionComplexity P ∧ extensionComplexity P ≤ 4*k ∧
    HasGeometricExtension P (4*k) ∧
    ∃ p : Fin (2^k*2^k) → Point 3, Function.Injective p ∧
      Set.range p = P.extremePoints ℝ ∧ WeakCharts (testColumn p) (2^k) ∧
      ∀ t, EndCharts (testColumn p) t → 2^k ≤ 12*t := by sorry
end FixedXC.Spatial.Grid
namespace FixedXC.Spatial.Grid
variable {n t N : ℕ} {k : Fin t → ℕ} {q : Fin n → Index N} {e : ∀ a, Fin (k a) → Fin n}
/-- The sum of square roots of chart sizes has a lower bound even when charts overlap and the sizes vary. -/
theorem root_cost (hq : Function.Surjective q)
    (he : Function.Surjective (fun x : Σ a, Fin (k a) => e x.1 x.2))
    (h : ∀ a, EndModel (testColumn (point ∘ q) ∘ e a)) :
    (N : ℝ)^2 ≤ Real.sqrt (12 * (N : ℝ)) * ∑ a, Real.sqrt ↑(k a) := by sorry
end FixedXC.Spatial.Grid

/-! ## Multiplicatively separated samples on the moment curve -/
namespace FixedXC.Direct
/-- Numeral instance for the original moment definition. -/
theorem moment._proof_1 : Nat.AtLeastTwo (1 + 1) :=
  @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)
variable {d : ℕ} {Q : ℝ}
/-- The power curve with coordinates of degrees one through `d`. -/
def moment (d : ℕ) (t : ℝ) : Point d := WithLp.toLp
    (@OfNat.ofNat ENNReal (nat_lit 2)
      (@instOfNatAtLeastTwo ENNReal (nat_lit 2) _ moment._proof_1))
    (fun j ↦ t^(j.val+1))
/-- For any fixed ratio above one, adjacent multiplicative separation gives a square-root times logarithm upper bound. -/
theorem moment_adjacent (d : ℕ) (hQ : 1 < Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ t : Fin n → ℝ, (∀ i, 0 < t i) →
      (∀ i j, i.val + 1 = j.val → Q * t i ≤ t j) →
      ∃ m : ℕ, (m : ℝ) ≤ C * (Real.sqrt n * Real.log n) ∧
        HasExtendedFormulation (convexHull ℝ (Set.range (moment d ∘ t))) m := by sorry
/-- Pairwise multiplicative separation gives the same type of estimate in the relative facet model. -/
theorem moment_geometric (d : ℕ) (hQ : 1 < Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ t : Fin n → ℝ, (∀ i, 0 < t i) →
      (∀ i j, i < j → Q * t i ≤ t j) →
      ∃ m : ℕ, (m : ℝ) ≤ C * (Real.sqrt n * Real.log n) ∧
        HasGeometricExtension (convexHull ℝ (Set.range (moment d ∘ t))) m := by sorry
/-- Above dimension one, some strictly separated samples also require at least square-root order. -/
theorem moment_range (hd : 2 ≤ d) (hQ : 1 < Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ t : Fin n → ℝ, (∀ i, 0 < t i) ∧ (∀ i j, i < j → Q * t i < t j) ∧
        2 * Real.sqrt n - 3 ≤
          (extensionComplexity (convexHull ℝ (Set.range (moment d ∘ t))) : ℝ) ∧
        (extensionComplexity (convexHull ℝ (Set.range (moment d ∘ t))) : ℝ) ≤
          C * (Real.sqrt n * Real.log n) := by sorry
end FixedXC.Direct
/-! ## Normalized dictionaries and finite menus

A menu is chosen before the target. Its user may choose a dictionary
and a coefficient vector after seeing the target. The ambient norm on real
coordinate functions is the supremum norm.
-/
namespace StructureCompetition
variable {X : Type*} [PseudoMetricSpace X] {ι : Type*}
/-- Closure of the outputs of a fixed strategy. -/
def closedAttainable (S : ι → Set X) (h : ι) : Set X :=
  closure (S h)
/-- Closure of all outputs over all strategies. -/
def globalClosure (S : ι → Set X) : Set X :=
  closure (⋃ h, S h)
/-- Distance to the closed output set of the chosen strategy. -/
noncomputable def strategyErr (S : ι → Set X) (h : ι) (x : X) : ℝ :=
  Metric.infDist x (closedAttainable S h)
/-- Least pointwise error across a nonempty finite menu. -/
noncomputable def menuPointErr (S : ι → Set X) (T : Finset ι) (hT : T.Nonempty) (x : X) : ℝ :=
  T.inf' hT (fun h => strategyErr S h x)
/-- Supremum of the pointwise menu error over the target set. -/
noncomputable def menuErr (S : ι → Set X) (K : Set X) (T : Finset ι) (hT : T.Nonempty) : ℝ :=
  sSup (menuPointErr S T hT '' K)
/-- Infimum of worst errors over nonempty menus of at most `j` strategies. -/
noncomputable def W (S : ι → Set X) (K : Set X) (j : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ (T : Finset ι) (hT : T.Nonempty), T.card ≤ j ∧ r = menuErr S K T hT }
/-- Worst distance to the closed union of attainable outputs. -/
noncomputable def W_inf (S : ι → Set X) (K : Set X) : ℝ :=
  sSup ((fun x => Metric.infDist x (globalClosure S)) '' K)
/-- Optimal worst error for one fixed strategy. -/
noncomputable def E_fixed (S : ι → Set X) (K : Set X) : ℝ :=
  W S K 1
/-- Difference between the one-strategy error and the adaptive error. -/
noncomputable def Gamma (S : ι → Set X) (K : Set X) : ℝ :=
  E_fixed S K - W_inf S K
end StructureCompetition
namespace PolygonXC.Dictionary
/-- Numeral instance for the original Coef definition. -/
theorem Coef._proof_1 : Nat.AtLeastTwo (1 + 1) :=
  @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)
open StructureCompetition Set
variable {n m r : ℕ}
/-- A dictionary of `r` columns in the unit cube of dimension `n`. -/
abbrev Dict (n r : ℕ) := Fin n → Fin r → Icc (0 : ℝ) 1
/-- A coefficient vector with each entry in the closed interval from zero to two. -/
abbrev Coef (r : ℕ) := Fin r → Icc (0 : ℝ)
  (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast Coef._proof_1))
/-- The linear combination of dictionary columns with the given coefficients. -/
def readout (D : Dict n r) (a : Coef r) (i : Fin n) : ℝ :=
  ∑ k, (D i k).val * (a k).val
/-- All vectors obtained from this dictionary and the allowed coefficients. -/
def strategy (D : Dict n r) : Set (Fin n → ℝ) := range (readout D)
/-- The family of column vectors of the supplied array. -/
def columns {L : Type} (A : Fin n → L → ℝ) : L → Fin n → ℝ := fun l i => A i l
/-- Optimal worst error for the columns using up to `j` dictionaries of width `r`. -/
def menuValue (A : Fin n → Fin m → ℝ) (r j : ℕ) :=
  W (strategy (n:=n) (r:=r)) (range (columns A)) j
/-- Adaptive error on the columns with unrestricted choice of width-`r` dictionary. -/
def adaptive (A : Fin n → Fin m → ℝ) (r : ℕ) :=
  W_inf (strategy (n := n) (r := r)) (range (columns A))
end PolygonXC.Dictionary
namespace FixedXC
open PolygonXC.Dictionary StructureCompetition
variable {n j r k : ℕ}
/-- Every unit-cube matrix with `n` columns, positive row count and rank at most `r` has zero optimal error for this menu budget. -/
def Feasible (r n w j : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ A : Matrix (Fin m) (Fin n) ℝ,
    (∀ i l, 0 ≤ A i l ∧ A i l ≤ 1) → A.rank ≤ r → menuValue A w j = 0
/-- Partitioning the columns into at most `j` groups of size at most `k` gives a power saving in dictionary width. -/
theorem power_menu (hn : 0 < n) (hj : 1 ≤ j) (hk : n ≤ j*k) (r : ℕ) :
    ∃ w : ℕ, (w : ℝ) ≤ 2 * (k : ℝ) ^ (1 - gain r) ∧ Feasible r n w j := by sorry
/-- For fixed rank the required width per group grows sublinearly in the group size. -/
theorem sublinear_menu (r s : ℕ) :
    ∃ N, ∀ k ≥ N, ∃ w, s*w ≤ k ∧
      ∀ n j : ℕ, 0 < n → 1 ≤ j → n ≤ j*k → Feasible r n w j := by sorry
/-- A sufficiently wide dictionary can cover any prescribed fixed multiple of its width in columns per group. -/
theorem long_coverage (r s : ℕ) (hs : 1 ≤ s) :
    ∃ N : ℕ, ∀ w ≥ N, ∀ n j : ℕ, 0 < n → 1 ≤ j → n ≤ j*(s*w) →
      Feasible r n w j := by sorry
/-- The rank extremum supplies an upper bound, and parameter counting gives a necessary inequality. -/
theorem menu_bounds {d : ℕ} (hd : 2 ≤ d) (hn : d+1 ≤ n) (hj : 1 ≤ j) :
    (∀ k w : ℕ, n ≤ j*k → worstRank (d+1) k ≤ w → Feasible (d+1) n w j) ∧
    (∀ w : ℕ, Feasible (d+1) n w j → 4 * (d*n) ≤ j * (w+d+1)^2) := by sorry
end FixedXC
namespace FixedXC
open PolygonXC.Dictionary StructureCompetition
variable {d n w j : ℕ}
/-- A single rank-bounded matrix gives the necessary inequality simultaneously for all widths and menu sizes. -/
theorem generic_menu_lower (hd : 2 ≤ d) (hn : d+1 ≤ n) :
    ∃ A : Matrix (Fin (n * (d+1))) (Fin n) ℝ,
      (∀ i l, 0 ≤ A i l ∧ A i l ≤ 1) ∧ A.rank ≤ d+1 ∧
      ∀ r j : ℕ, 1 ≤ j → menuValue A r j = 0 → 4 * (d * n) ≤ j * (r + d + 1) ^ 2 := by sorry
/-- Below this budget the positive finite-menu gap persists under sufficiently small entrywise perturbations. -/
theorem generic_menu_obstruction (hd : 2 ≤ d) (hn : d+1 ≤ n) :
    ∃ A : Matrix (Fin (n * (d+1))) (Fin n) ℝ,
      (∀ i l, 0 ≤ A i l ∧ A i l ≤ 1) ∧ A.rank ≤ d+1 ∧
      ∀ r j : ℕ, 1 ≤ r → 1 ≤ j → j * (r + d + 1) ^ 2 < 4 * (d * n) →
        adaptive A r = 0 ∧ 0 < menuValue A r j ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ B : Fin (n * (d+1)) → Fin n → ℝ, (∀ i l, |A i l - B i l| ≤ δ) →
          adaptive B r + δ ≤ menuValue B r j ∧
          δ ≤ Gamma (strategy (n := n * (d+1)) (r := r)) (Set.range (columns B)) := by sorry
/-- For every positive width and menu size there is a stable strict improvement from adding one more dictionary. -/
theorem adjacent_gap (hd : 2 ≤ d) (hw : 1 ≤ w) (hj : 1 ≤ j) :
    ∃ n m : ℕ, 0 < n ∧ 0 < m ∧
      (∀ l, 0 < l → l < n → Feasible (d+1) l w j) ∧ Feasible (d+1) n w (j+1) ∧
      ∃ A : Matrix (Fin m) (Fin n) ℝ,
        (∀ i l, 0 ≤ A i l ∧ A i l ≤ 1) ∧ A.rank ≤ d+1 ∧
        0 < menuValue A w j ∧ menuValue A w (j+1) = 0 ∧ adaptive A w = 0 ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ B : Fin m → Fin n → ℝ, (∀ i l, |A i l - B i l| ≤ δ) →
          menuValue B w (j+1) + δ ≤ menuValue B w j ∧
          δ ≤ Gamma (strategy (n := m) (r := w)) (Set.range (columns B)) := by sorry
end FixedXC

/-! ## Compact convex targets, exactness and rates -/
namespace FixedXC.Conic
variable {n : ℕ}
/-- Each coordinate lies between zero and one, inclusive. -/
def Box (x : Fin n → ℝ) : Prop := ∀ i, 0 ≤ x i ∧ x i ≤ 1
end FixedXC.Conic
namespace FixedXC.Library
open PolygonXC.Dictionary StructureCompetition Set
open scoped Topology
variable {n m w j : ℕ} {K : Set (Fin n → ℝ)}
/-- Optimal worst error over the target set using up to `j` dictionaries of width `w`. -/
def error (K : Set (Fin n → ℝ)) (w j : ℕ) :=
  W (strategy (n := n) (r := w)) K j
/-- For a compact convex nonempty target in the cube the least width admitting an exact finite menu is the dimension of its linear span. -/
theorem threshold (hc : IsCompact K) (hn : K.Nonempty) (hv : Convex ℝ K)
    (hb : ∀ x ∈ K, Conic.Box x) (w : ℕ) :
    ((∃ j : ℕ, 1 ≤ j ∧ error K w j = 0) ↔ Set.finrank ℝ K ≤ w) ∧
    (Set.finrank ℝ K ≤ w → error K w ((max n 1)^(w-1)) = 0) := by sorry
/-- Below that threshold every finite budget has positive error at positive width, while the errors tend to zero. -/
theorem only_in_the_limit (hc : IsCompact K) (hn : K.Nonempty)
    (hv : Convex ℝ K) (hb : ∀ x ∈ K, Conic.Box x) (hw : 1 ≤ w)
    (hlt : w < Set.finrank ℝ K) :
    (∀ j : ℕ, 1 ≤ j → 0 < error K w j) ∧
      W_inf (strategy (n := n) (r := w)) K = 0 ∧
      Filter.Tendsto (error K w) Filter.atTop (𝓝 0) := by sorry
/-- The smallest finite subset witnessing positive error at width `w` and budget `j` has exactly `j*w+1` elements. -/
theorem smallest_witness (hv : Convex ℝ K) (hn : K.Nonempty)
    (hb : ∀ x ∈ K, Conic.Box x) (hw : 1 ≤ w) (hr : w < Set.finrank ℝ K)
    (hj : 1 ≤ j) :
    IsLeast {m : ℕ | ∃ T : Finset (Fin n → ℝ), T.card = m ∧ T.Nonempty ∧
      (T : Set (Fin n → ℝ)) ⊆ K ∧ 0 < error (T : Set (Fin n → ℝ)) w j} (j*w+1) := by sorry
/-- Convexifying the columns preserves the one-dictionary error and gives the rank threshold and sharp witness count on the hull. -/
theorem profile [NeZero m] (A : Matrix (Fin n) (Fin m) ℝ)
    (hb : ∀ i l, 0 ≤ A i l ∧ A i l ≤ 1) (w : ℕ) :
    let C := convexHull ℝ (range (columns A))
    error C w 1 = menuValue A w 1 ∧
    ((∃ j : ℕ, 1 ≤ j ∧ error C w j = 0) ↔ A.rank ≤ w) ∧
    (A.rank ≤ w → error C w ((max n 1)^(w-1)) = 0) ∧
    (1 ≤ w → w < A.rank →
      (∀ j : ℕ, 1 ≤ j → 0 < error C w j) ∧
      W_inf (strategy (n := n) (r := w)) C = 0 ∧
      Filter.Tendsto (error C w) Filter.atTop (𝓝 0) ∧
      ∀ j : ℕ, 1 ≤ j → IsLeast {l : ℕ | ∃ T : Finset (Fin n → ℝ),
        T.card = l ∧ T.Nonempty ∧ (T : Set (Fin n → ℝ)) ⊆ C ∧
        0 < error (T : Set (Fin n → ℝ)) w j} (j*w+1)) := by sorry
/-- For any fixed width at least three, the required menu size at the threshold can grow without bound as the ambient dimension varies. -/
theorem long_at_threshold {w j : ℕ} (hw : 3 ≤ w) (hj : 1 ≤ j) :
    ∃ n : ℕ, ∃ L : Set (Fin n → ℝ), L.Finite ∧ L.Nonempty ∧ (∀ x ∈ L, Conic.Box x) ∧
    let K := convexHull ℝ L
    Set.finrank ℝ K = w ∧ 0 < error K w j ∧
      error K w ((max n 1)^(w-1)) = 0 ∧
      W_inf (strategy (n := n) (r := w)) K = 0 := by sorry
end FixedXC.Library
namespace FixedXC.Library
variable {n s w : ℕ} {K : Set (Fin n → ℝ)}
/-- Explicit upper constant depending on ambient dimension, span dimension and width. -/
def netConstant (n s w : ℕ) : ℝ :=
  (max n 1 : ℕ) ^ (s-1) * (((s-w : ℕ):ℝ)+1) * (3 * (((s-w : ℕ):ℝ)+1)) ^ (s-w)
/-- For positive width below span dimension the optimal error to the power `s-w` has exact order `1/j`. -/
theorem sharp_decay (hc : IsCompact K) (hn : K.Nonempty) (hv : Convex ℝ K)
    (hb : ∀ x ∈ K, Conic.Box x) (hr : Set.finrank ℝ K = s) (hw : 1 ≤ w) (hs : w < s) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, 1 ≤ j →
      c ≤ (j : ℝ) * (error K w j)^(s-w) ∧
      (j : ℝ) * (error K w j)^(s-w) ≤ netConstant n s w := by sorry
end FixedXC.Library

end
