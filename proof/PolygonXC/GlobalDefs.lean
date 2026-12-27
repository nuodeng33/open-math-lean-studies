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
module

public import PolygonXCStatementCore

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Hull

/-!
# The original formulation of polygon extension complexity

The notation is from `FormalConjecturesForMathlib.Geometry.2d` (copyright 2025 The Formal
Conjectures Authors). The definitions and the elementary upper-bound lemma are reproduced
from `FormalConjectures.Paper.PolygonExtensionComplexity`. We import Mathlib directly and
omit the external database annotations.
-/

@[expose] public section

open EuclideanGeometry
open scoped EuclideanGeometry Matrix

namespace PolygonExtensionComplexity

/-- If $P \subseteq \mathbb{R}^2$ admits a linear extended formulation of size $m$, then
$\mathrm{xc}(P) \le m$. -/
theorem extensionComplexity_le {P : Set ℝ²} {m : ℕ} (h : HasExtendedFormulation P m) :
    extensionComplexity P ≤ m :=
  Nat.sInf_le h

end PolygonExtensionComplexity
