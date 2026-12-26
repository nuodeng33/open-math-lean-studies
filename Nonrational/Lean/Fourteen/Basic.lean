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

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-! The original geometric definitions from Formal Conjectures at
685248b9d6c7d694d8f07fa39723ebd7d4c32768, with witnesses for a finite incidence pattern. -/

@[expose] public section

namespace NonrationalFourPolytopes

/-- Vertex sets of full-dimensional four-polytopes. Requiring the extreme points to be
exactly the listed points makes the vertex count independent of the chosen generators. -/
def IsVertexSet (V : Finset (Fin 4 → ℝ)) : Prop :=
  let P := convexHull ℝ (V : Set (Fin 4 → ℝ))
  affineSpan ℝ P = ⊤ ∧ P.extremePoints ℝ = (V : Set (Fin 4 → ℝ))

/-- The nonempty face poset of the hull of $V$, including its greatest face. -/
abbrev Faces (V : Finset (Fin 4 → ℝ)) :=
  {F : Set (Fin 4 → ℝ) // IsExposed ℝ (convexHull ℝ (V : Set (Fin 4 → ℝ))) F ∧ F.Nonempty}

/-- Vertex counts for which some combinatorial type has no rational realization. -/
def vertexCounts : Set ℕ :=
  {n | ∃ V : Finset (Fin 4 → ℝ), IsVertexSet V ∧ V.card = n ∧
    ¬ ∃ W : Finset (Fin 4 → ℝ), IsVertexSet W ∧
      (∀ w ∈ W, ∀ i, ∃ q : ℚ, (q : ℝ) = w i) ∧ Nonempty (Faces V ≃o Faces W)}

end NonrationalFourPolytopes

namespace Fourteen
open NonrationalFourPolytopes
noncomputable section
set_option autoImplicit false

abbrev Point := Fin 4 → ℝ
abbrev Vec := Fin 5 → ℝ
abbrev Form := Vec →ₗ[ℝ] ℝ

def hom (w : Point) : Vec := Fin.cons 1 w

/-- Bit i is set precisely when point i is on the indicated supporting hyperplane.
The point order is X, Y, Z, A, B, C, D, E, F, z, d, U, V, W. -/
def masks : Fin 20 → ℕ :=
  ![2203, 1131, 163, 781, 8485, 8741, 281, 1641, 2481, 2138, 12962, 5666, 7362, 844, 340, 7764, 10516, 14980, 344, 10656]

def onFace (f : Fin 20) (i : Fin 14) : Bool := (masks f).testBit i.val

def Pattern (p : Fin 14 → Vec) (L : Fin 20 → Form) : Prop :=
  ∀ f i, if onFace f i then L f (p i) = 0 else 0 < L f (p i)

def RatVec (p : Fin 14 → Vec) : Prop :=
  ∀ i k, ∃ q : ℚ, (q : ℝ) = p i k

def RationalModel : Prop := ∃ (p : Fin 14 → Vec) (L : Fin 20 → Form), Pattern p L ∧ RatVec p

end
end Fourteen
