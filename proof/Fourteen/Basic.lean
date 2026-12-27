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

public import NonrationalStatementCore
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




end NonrationalFourPolytopes

namespace Fourteen
open NonrationalFourPolytopes
noncomputable section
set_option autoImplicit false







def RationalModel : Prop := ∃ (p : Fin 14 → Vec) (L : Fin 20 → Form), Pattern p L ∧ RatVec p

end
end Fourteen
