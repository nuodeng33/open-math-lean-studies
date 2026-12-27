module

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
