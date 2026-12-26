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

/-- If $P \subseteq \mathbb{R}^2$ admits a linear extended formulation of size $m$, then
$\mathrm{xc}(P) \le m$. -/
theorem extensionComplexity_le {P : Set ℝ²} {m : ℕ} (h : HasExtendedFormulation P m) :
    extensionComplexity P ≤ m :=
  Nat.sInf_le h

end PolygonExtensionComplexity
