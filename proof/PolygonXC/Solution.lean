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

public import PolygonXCStatementCore

public import PolygonXC.Chain
public import PolygonXC.Global
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Affine

/-! The two polygon predicates are taken from FormalConjecturesForMathlib.Geometry.2d.
The concluding statement follows FormalConjectures.Paper.PolygonExtensionComplexity
(copyright 2026 The Formal Conjectures Authors). The proof below is new. -/

@[expose] public section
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

/-- An actual bounded linear extension, valid for any nonempty planar list. -/
theorem planar_hull_formulation {n : ℕ} (hn : 0 < n) (p : Fin n → ℝ²) :
    ∃ m : ℕ, HasExtendedFormulation (convexHull ℝ (Set.range p)) m ∧
      (m : ℝ) ≤ 168 * Real.sqrt (n : ℝ) + 6 := by
  simpa only [show (2 : ℝ) * 84 = 168 by norm_num] using
    PolygonXC.formulation_of_chainBound 84 (by norm_num) PolygonXC.Blocks.chain_bound n hn p

/-- Planar case of the conjecture stated immediately after Theorem 1.3 in Kwan, Sauermann, and
Zhao (2022, arXiv:2006.08836): there exists an absolute constant $C > 0$ such that every convex
$n$-gon $P \subset \mathbb{R}^2$ ($n \ge 3$) has linear extension complexity
$\mathrm{xc}(P) \le C \sqrt{n}$. -/
theorem polygon_extension_complexity_sqrt :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 3 ≤ n → ∀ (p : Fin n → ℝ²),
      IsConvexPolygon p →
      (extensionComplexity (convexHull ℝ (Set.range p)) : ℝ) ≤
        C * Real.sqrt (n : ℝ) := by
  refine ⟨174, by norm_num, ?_⟩
  intro n hn p _
  simpa only [show (2 : ℝ) * 84 + 6 = 174 by norm_num] using
    PolygonXC.extensionComplexity_le_of_chainBound 84 (by norm_num)
      PolygonXC.Blocks.chain_bound n hn p

end PolygonExtensionComplexity
