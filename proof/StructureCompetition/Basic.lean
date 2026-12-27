module

public import NonrationalStatementCore
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Basic Definitions for Structure Competition

Core definitions from §1 of `StructureCompetition/INTRINSIC.md`:
- `closedAttainable S h` (`B_h = closure (S_h)`)
- `globalClosure S` (`L = closure (⋃ h, S_h)`)
- `strategyErr S h x` (`e_h(x) = dist(x, B_h)`)
- `menuPointErr S T hT x` (`min_{h ∈ T} e_h(x)`)
- `menuErr S K T hT` (`sup_{x ∈ K} min_{h ∈ T} e_h(x)`)
- `W S K j` (`W_j`), `W_inf S K` (`W_∞`), `E_fixed S K` (`W_1`), `Gamma S K` (`W_1 - W_∞`)
-/

@[expose] public section

namespace StructureCompetition

variable {X : Type*} [PseudoMetricSpace X] {ι : Type*}










end StructureCompetition
