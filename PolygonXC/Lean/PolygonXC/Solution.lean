/-
Copyright 2025 The Formal Conjectures Authors.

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
module

public import PolygonXC.Comparison
public import PolygonXC.Global
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Affine

/-! The two polygon predicates are taken from FormalConjecturesForMathlib.Geometry.2d.
The concluding statement follows FormalConjectures.Paper.PolygonExtensionComplexity
(copyright 2026 The Formal Conjectures Authors). The proof below is new. -/

@[expose] public section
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

/-- An actual bounded linear extension, valid for any nonempty planar list. -/
theorem planar_hull_formulation {n : ℕ} (hn : 0 < n) (p : Fin n → ℝ²) :
    ∃ m : ℕ, HasExtendedFormulation (convexHull ℝ (Set.range p)) m ∧
      (m : ℝ) ≤ 8388928 * Real.sqrt (n : ℝ) + 6 := by
  simpa only [show (2 : ℝ) * 4194464 = 8388928 by norm_num] using
    PolygonXC.formulation_of_chainBound 4194464 (by norm_num) PolygonXC.chain_bound n hn p

/-- Planar case of the conjecture stated immediately after Theorem 1.3 in Kwan, Sauermann, and
Zhao (2022, arXiv:2006.08836): there exists an absolute constant $C > 0$ such that every convex
$n$-gon $P \subset \mathbb{R}^2$ ($n \ge 3$) has linear extension complexity
$\mathrm{xc}(P) \le C \sqrt{n}$. -/
theorem polygon_extension_complexity_sqrt :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 3 ≤ n → ∀ (p : Fin n → ℝ²),
      IsConvexPolygon p →
      (extensionComplexity (convexHull ℝ (Set.range p)) : ℝ) ≤
        C * Real.sqrt (n : ℝ) := by
  refine ⟨8388934, by norm_num, ?_⟩
  intro n hn p _
  simpa only [show (2 : ℝ) * 4194464 + 6 = 8388934 by norm_num] using
    PolygonXC.extensionComplexity_le_of_chainBound 4194464 (by norm_num)
      PolygonXC.chain_bound n hn p

end PolygonExtensionComplexity
