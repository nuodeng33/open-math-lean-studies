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

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.Compact

@[expose] public section
set_option autoImplicit false

/- Original module: Fourteen.Basic -/
section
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

end
end Fourteen
end

/- Original module: Fourteen.Anchors -/
section
set_option autoImplicit false
noncomputable section
namespace Fourteen
variable {p : Fin 14 → Vec} {L : Fin 20 → Form}
def Propagates (v : Fin 14 → Vec) (a b c d : Fin 14) : Prop :=
  ∀ D : Form, D (v a) = 0 → D (v b) = 0 → D (v c) = 0 → D (v d) = 0

structure Seven (v : Fin 14 → Vec) : Prop where
  viaBEUX : Propagates v 4 7 11 0
  viaXDdA : Propagates v 0 6 10 3
  viaYzVC : Propagates v 1 9 12 5
  viaYBUA : Propagates v 1 4 11 3
  viaZzAF : Propagates v 2 9 3 8
  viaEFUC : Propagates v 7 8 11 5
  viaXZWC : Propagates v 0 2 13 5

end Fourteen
end
end

/- Original module: Fourteen.Chart -/
section
set_option autoImplicit false
noncomputable section
namespace Fourteen
def ratio (p : Fin 14 → Vec) (L : Fin 20 → Form) : ℝ :=
  (L 17 (p 1) / L 15 (p 1)) * L 15 (p 0) / L 17 (p 0)

end Fourteen
end
end

/- Original module: Fourteen.TransferPattern -/
section
set_option autoImplicit false
noncomputable section
namespace Fourteen.Transfer
structure Certificate (n : ℕ) (F : Type) where
  incident : F → Fin n → Bool
  separates : ∀ i j, i ≠ j → ∃ f, incident f i = true ∧ incident f j = false
  touches : ∀ f, ∃ i, incident f i = true
  corners : Fin 5 → Fin n
  walls : Fin 5 → F
  triangular : ∀ i j, i ≤ j → incident (walls i) (corners j) = decide (i < j)

lemma separates : ∀ i j : Fin 14, i ≠ j →
    ∃ f : Fin 20, onFace f i = true ∧ onFace f j = false := by
  decide

lemma touches : ∀ f : Fin 20, ∃ i : Fin 14, onFace f i = true := by
  decide

def corners : Fin 5 → Fin 14 := ![0, 4, 6, 3, 1]

def walls : Fin 5 → Fin 20 := ![9, 1, 0, 2, 3]

lemma triangular :
    ∀ i j, i ≤ j → onFace (walls i) (corners j) = decide (i < j) := by
  decide

def table : Certificate 14 (Fin 20) :=
  ⟨onFace, separates, touches, corners, walls, triangular⟩

end Fourteen.Transfer
end
end

/- Original module: Fourteen.TransferShared -/
section
set_option autoImplicit false
noncomputable section
open NonrationalFourPolytopes
namespace Fourteen.Transfer
variable {n : ℕ}
def vertices (p : Fin n → Point) : Finset Point := Finset.univ.image p

end Fourteen.Transfer
end
end

/- Original module: Fourteen.Field -/
section
set_option autoImplicit false
noncomputable section
open NonrationalFourPolytopes
namespace Fourteen
/-- A subfield realization is allowed to relabel every face. -/
def DefinedOver (V : Finset Point) (K : Subfield ℝ) : Prop :=
  ∃ W : Finset Point, IsVertexSet W ∧ (∀ w ∈ W, ∀ k, w k ∈ K) ∧
    Nonempty (Faces V ≃o Faces W)

end Fourteen
end
end

/- Original module: Fourteen.ThirteenBasic -/
section
set_option autoImplicit false
noncomputable section
namespace Thirteen
open Fourteen
/-- Point labels in order X, Y, Z, A, B, C, D, E, F, z, U, V, W. -/
def masks : Fin 21 → ℕ :=
  ![7812, 3668, 3266, 5396, 344, 5536, 4768, 281, 2633, 1457, 1179, 2123, 163, 2595, 781, 4389, 4645, 1114, 2722, 844, 340]

def onFace (f : Fin 21) (i : Fin 13) : Bool := (masks f).testBit i.val

def Pattern (p : Fin 13 → Vec) (L : Fin 21 → Form) : Prop :=
  ∀ f i, if onFace f i then L f (p i) = 0 else 0 < L f (p i)

end Thirteen
end
end

/- Original module: Fourteen.ThirteenRidges -/
section
set_option autoImplicit false
noncomputable section
namespace Thirteen
open Fourteen
def slot : Fin 14 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 11, 12]

end Thirteen
end
end

/- Original module: Fourteen.ThirteenObstruction -/
section
set_option autoImplicit false
noncomputable section
namespace Thirteen
open Fourteen
def ratio (p : Fin 13 → Vec) (L : Fin 21 → Form) : ℝ :=
  (L 0 (p 1) / L 1 (p 1)) * L 1 (p 0) / L 0 (p 0)

end Thirteen
end
end

/- Original module: Fourteen.ThirteenTransfer -/
section
set_option autoImplicit false
noncomputable section
open NonrationalFourPolytopes
namespace Thirteen.Transfer
open Fourteen
def table : Fourteen.Transfer.Certificate 13 (Fin 21) where
  incident := Thirteen.onFace
  separates := by decide
  touches := by decide
  corners := ![6, 7, 2, 10, 11]
  walls := ![0, 1, 2, 18, 3]
  triangular := by decide

abbrev vertices (p : Fin 13 → Point) : Finset Point := Fourteen.Transfer.vertices p

end Thirteen.Transfer
end
end

/- Original module: Fourteen.AffineIntegral -/
section
set_option autoImplicit false
noncomputable section
namespace Fourteen.Integral
abbrev Row := Fin 5 → ℤ

def product (a b : Row) : ℤ :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 + a 4 * b 4

end Fourteen.Integral
end
end

/- Original module: Fourteen.Rank -/
section
set_option autoImplicit false
noncomputable section
namespace Fourteen
namespace Support
open scoped Classical
variable {m n : ℕ}
abbrev Table (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

def Fits (B : Fin m → Fin n → Bool) (M : Table m n) : Prop :=
  ∀ f i, if B f i then M f i = 0 else 0 < M f i

def ranks (B : Fin m → Fin n → Bool) (K : Subfield ℝ) : Set ℕ :=
  {r | ∃ M : Table m n, (∀ f i, M f i ∈ K) ∧ Fits B M ∧ M.rank = r}

end Support
end Fourteen
end
end

/- Original module: StructureCompetition.Basic -/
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

/- Original module: Fourteen.Menu -/
section
set_option autoImplicit false
noncomputable section
namespace Fourteen.Menu
open StructureCompetition
abbrev Profile (n : ℕ) := Fin n → ℝ

end Fourteen.Menu
end
end

/- Original module: Fourteen.MenuSupport -/
section
set_option autoImplicit false
noncomputable section
namespace Fourteen.Menu
open StructureCompetition
/-- Every list with coordinates in `K` is allowed. -/
abbrev Config (n : ℕ) (K : Subfield ℝ) :=
  {p : Fin n → Point // ∀ i k, p i k ∈ K}

/-- Positive support indicators of real affine forms nonnegative on the list. -/
def outputs {n : ℕ} (p : Fin n → Point) : Set (Profile n) :=
  {x | ∃ A : Point →ᵃ[ℝ] ℝ, (∀ i, 0 ≤ A (p i)) ∧
    ∀ i, x i = if 0 < A (p i) then 1 else 0}

def strategy (n : ℕ) (K : Subfield ℝ) (p : Config n K) : Set (Profile n) :=
  outputs p.val

end Fourteen.Menu
namespace Fourteen.Menu
open StructureCompetition
variable {n : ℕ} {F : Type} (C : Transfer.Certificate n F)
/-- The mask marks zeros, whereas the vector records the positive support. -/
def row (f : F) : Profile n := fun i ↦ if C.incident f i then 0 else 1

def targets : Set (Profile n) := Set.range (row C)

end Fourteen.Menu
end
end

/- Original module: Fourteen.MenuRelabel -/
section
set_option autoImplicit false
noncomputable section
namespace Fourteen.Menu
open NonrationalFourPolytopes StructureCompetition
variable {n : ℕ} {F : Type} (C : Transfer.Certificate n F)
variable {C}
open Classical in
/-- A single field-dependent scalar describes both the fixed error and the advantage. -/
def value (K : Subfield ℝ) : ℝ := if Real.sqrt 5 ∈ K then 0 else 1

end Fourteen.Menu
end
end

/- Original module: Fourteen.MenuInstances -/
section
set_option autoImplicit false
noncomputable section
namespace Fourteen.Menu
open StructureCompetition
abbrev targets14 := targets Fourteen.Transfer.table

abbrev targets13 := targets Thirteen.Transfer.table

end Fourteen.Menu
end
end

/- Original module: Fourteen.LimitData -/
section
set_option autoImplicit false
namespace Fourteen.LimitFamily
abbrev Quad := ℤ × ℤ × ℤ

abbrev Quart := ℤ × ℤ × ℤ × ℤ × ℤ

/-- Both examples use the same certificate format. -/
structure Table (m n : ℕ) where
  points : Fin n → Fin 5 → Quad
  forms : Fin m → Fin 5 → Quart
  mask : Fin m → Fin n → Bool
  row : Fin m
  col : Fin n
  weight : Quart

end Fourteen.LimitFamily
end

/- Original module: Fourteen.LimitEval -/
section
set_option autoImplicit false
noncomputable section
namespace Fourteen.LimitFamily
def asForm (v : Vec) : Form where
  toFun p := v 0 * p 0 + v 1 * p 1 + v 2 * p 2 + v 3 * p 3 + v 4 * p 4
  map_add' p q := by simp only [Pi.add_apply]; ring
  map_smul' a p := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

end Fourteen.LimitFamily
end
end

/- Original module: Fourteen.LimitPattern -/
section
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace Fourteen.LimitFamily
namespace Table
variable {m n : ℕ} {d : Table m n}
/-- All unchanged entries, with a uniform lower bound on the positive ones. -/
def fixedEntries (d : Table m n) (p : Fin n → Vec) (v : Fin m → Vec) : Prop :=
  ∀ (f : Fin m) (i : Fin n), ¬ (f = d.row ∧ i = d.col) →
    if d.mask f i then asForm (v f) (p i) = 0 else 1 ≤ asForm (v f) (p i)

end Table
end Fourteen.LimitFamily
end
end

/- Original module: Fourteen.ThirteenLimit -/
section
set_option autoImplicit false
noncomputable section
open Filter Topology
open Fourteen
namespace Thirteen
namespace LimitFamily
open Fourteen.LimitFamily
def points : Fin 13 → Fin 5 → Quad :=
  ![![(8,16,8), (4,9,5), (8,16,8), (4,9,5), (-24,-48,-24)],
    ![(8,16,8), (8,16,8), (0,0,0), (16,32,16), (-20,-37,-17)],
    ![(0,0,0), (0,0,0), (1,2,1), (0,0,0), (0,0,0)],
    ![(12,25,13), (4,9,5), (8,16,8), (8,18,10), (-24,-48,-24)],
    ![(1,2,1), (0,0,0), (1,2,1), (0,0,0), (1,2,1)],
    ![(96,200,104), (96,200,104), (192,400,208), (64,128,64), (-432,-864,-429)],
    ![(1,2,1), (0,0,0), (0,0,0), (3,6,3), (0,0,0)],
    ![(0,0,0), (1,2,1), (0,0,0), (1,2,1), (0,0,0)],
    ![(24,50,26), (8,18,10), (48,100,52), (0,0,0), (-44,-87,-43)],
    ![(0,0,0), (0,0,0), (1,2,1), (4,8,4), (-1,-2,-1)],
    ![(0,0,0), (0,0,0), (0,0,0), (0,0,0), (1,2,1)],
    ![(0,0,0), (0,0,0), (0,0,0), (1,2,1), (0,0,0)],
    ![(0,0,0), (48,88,39), (192,352,156), (16,16,-1), (-144,-264,-117)]]

def forms : Fin 21 → Fin 5 → Quart :=
  ![![(1,4,6,4,1), (0,0,0,0,0), (0,0,0,0,0), (0,0,0,0,0), (0,0,0,0,0)],
    ![(0,0,0,0,0), (1,4,6,4,1), (0,0,0,0,0), (0,0,0,0,0), (0,0,0,0,0)],
    ![(0,0,0,0,0), (0,0,0,0,0), (1,4,6,4,1), (0,0,0,0,0), (0,0,0,0,0)],
    ![(0,0,0,0,0), (0,0,0,0,0), (0,0,0,0,0), (1,4,6,4,1), (0,0,0,0,0)],
    ![(-336,-1464,-2385,-1722,-465), (2672,10984,16923,11582,2971), (16,72,121,90,25),
      (112,488,795,574,155), (320,1392,2264,1632,440)],
    ![(0,-4,-13,-14,-5), (-48,-184,-263,-166,-39), (8,34,54,38,10),
      (48,184,263,166,39), (0,0,0,0,0)],
    ![(2400,8936,12404,7606,1738), (-48,-184,-263,-166,-39), (608,2344,3372,2144,508),
      (48,184,263,166,39), (800,3080,4424,2808,664)],
    ![(-112,-488,-795,-574,-155), (400,1560,2277,1474,357), (48,216,363,270,75),
      (112,488,795,574,155), (64,272,432,304,80)],
    ![(0,0,0,0,0), (16,64,96,64,16), (4,17,27,19,5), (0,0,0,0,0), (4,17,27,19,5)],
    ![(-4,-17,-27,-19,-5), (-12,-49,-75,-51,-13), (4,17,27,19,5), (12,49,75,51,13), (0,0,0,0,0)],
    ![(-1,-4,-6,-4,-1), (-1,-4,-6,-4,-1), (1,4,6,4,1), (1,4,6,4,1), (0,0,0,0,0)],
    ![(0,0,0,0,0), (160,616,888,568,136), (112,440,651,430,107), (0,0,0,0,0), (64,256,384,256,64)],
    ![(32,148,255,194,55), (-48,-160,-189,-90,-13), (64,236,321,190,41),
      (48,160,189,90,13), (32,128,192,128,32)],
    ![(48,184,267,174,43), (32,104,120,56,8), (32,120,168,104,24),
      (0,0,0,0,0), (32,120,168,104,24)],
    ![(-4,-17,-27,-19,-5), (100,399,597,397,99), (0,0,0,0,0), (4,17,27,19,5), (16,68,108,76,20)],
    ![(512,1776,2264,1251,251), (1280,5424,8560,5965,1549), (0,0,0,0,0),
      (768,2800,3800,2275,507), (512,2048,3072,2048,512)],
    ![(544,1920,2506,1431,301), (1120,4320,6218,3956,938), (0,0,0,0,0),
      (96,368,526,332,78), (384,1472,2104,1328,312)],
    ![(-3,-12,-18,-12,-3), (1,4,6,4,1), (3,12,18,12,3), (1,4,6,4,1), (0,0,0,0,0)],
    ![(20,77,111,71,17), (0,0,0,0,0), (8,32,48,32,8), (0,0,0,0,0), (8,32,48,32,8)],
    ![(-12,-51,-81,-57,-15), (124,497,747,499,125), (0,0,0,0,0),
      (4,17,27,19,5), (16,68,108,76,20)],
    ![(-24,-102,-162,-114,-30), (204,819,1233,825,207), (0,0,0,0,0),
      (8,34,54,38,10), (24,102,162,114,30)]]

def data : Table 21 13 where
  points := points
  forms := forms
  mask := Thirteen.onFace
  row := 3
  col := 12
  weight := (1,4,6,4,1)

abbrev fixedEntries := data.fixedEntries

end LimitFamily
end Thirteen
end
end

/- Original module: Fourteen.Limit -/
section
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace Fourteen
namespace LimitFamily
def points : Fin 14 → Fin 5 → Quad :=
  ![![(8,16,8), (4,9,5), (8,16,8), (-16,-32,-16), (-32,-64,-32)],
    ![(1,2,1), (1,2,1), (0,0,0), (-2,-4,-2), (-1,-2,-1)],
    ![(0,0,0), (0,0,0), (1,2,1), (0,0,0), (0,0,0)],
    ![(12,25,13), (4,9,5), (8,16,8), (-12,-23,-11), (-36,-73,-37)],
    ![(1,2,1), (0,0,0), (1,2,1), (9,18,9), (-4,-8,-4)],
    ![(4,9,5), (4,9,5), (8,16,8), (-24,-50,-26), (-24,-46,-22)],
    ![(1,2,1), (0,0,0), (0,0,0), (0,0,0), (0,0,0)],
    ![(0,0,0), (1,2,1), (0,0,0), (0,0,0), (0,0,0)],
    ![(48,112,65), (16,40,25), (96,200,104), (240,392,147), (-288,-576,-286)],
    ![(0,0,0), (0,0,0), (1,2,1), (-2,-4,-2), (1,2,1)],
    ![(1,2,1), (0,0,0), (0,0,0), (-1,-2,-1), (1,2,1)],
    ![(0,0,0), (0,0,0), (0,0,0), (1,2,1), (0,0,0)],
    ![(0,0,0), (0,0,0), (0,0,0), (0,0,0), (1,2,1)],
    ![(0,0,0), (16,32,15), (64,128,64), (-128,-256,-128), (-64,-80,-16)]]

def forms : Fin 20 → Fin 5 → Quart :=
  ![![(1,4,6,4,1), (0,0,0,0,0), (3,12,18,12,3), (0,0,0,0,0), (1,4,6,4,1)],
    ![(0,0,0,0,0), (24,96,144,96,24), (36,141,207,135,33), (8,32,48,32,8), (8,32,48,32,8)],
    ![(24,102,162,114,30), (0,0,0,0,0), (48,192,288,192,48), (4,19,33,25,7), (16,64,96,64,16)],
    ![(4,17,27,19,5), (72,288,432,288,72), (0,0,0,0,0), (4,17,27,19,5), (8,34,54,38,10)],
    ![(4608,19456,30272,20480,5050), (33792,107264,120768,55056,7760), (0,0,0,0,0),
      (2048,7168,8832,4352,640), (4352,15744,20544,11304,2155)],
    ![(32,144,242,180,50), (256,928,1248,736,160), (0,0,0,0,0),
      (16,64,95,62,15), (32,128,190,124,30)],
    ![(704,3152,5284,3931,1095), (4224,20416,36168,27984,8008), (1152,4576,6712,4298,1010),
      (192,976,1828,1499,455), (896,4128,7112,5430,1550)],
    ![(0,0,0,0,0), (40,160,240,160,40), (4,17,27,19,5), (4,17,27,19,5), (4,17,27,19,5)],
    ![(8,34,54,38,10), (0,0,0,0,0), (8,26,30,14,2), (0,0,0,0,0), (4,15,21,13,3)],
    ![(0,0,0,0,0), (1,4,6,4,1), (4,16,24,16,4), (0,0,0,0,0), (1,4,6,4,1)],
    ![(2,8,12,8,2), (0,0,0,0,0), (2,8,12,8,2), (1,4,6,4,1), (0,0,0,0,0)],
    ![(1,4,6,4,1), (1,4,6,4,1), (2,8,12,8,2), (1,4,6,4,1), (0,0,0,0,0)],
    ![(0,0,0,0,0), (0,0,0,0,0), (1,4,6,4,1), (0,0,0,0,0), (0,0,0,0,0)],
    ![(0,0,0,0,0), (84,337,507,339,85), (0,0,0,0,0), (4,17,27,19,5), (8,34,54,38,10)],
    ![(0,0,0,0,0), (1632,6880,10850,7588,1986), (0,0,0,0,0),
      (64,288,484,360,100), (144,648,1089,810,225)],
    ![(0,0,0,0,0), (1,4,6,4,1), (0,0,0,0,0), (0,0,0,0,0), (0,0,0,0,0)],
    ![(64,288,484,360,100), (96,320,378,180,26), (0,0,0,0,0), (0,0,0,0,0), (16,72,121,90,25)],
    ![(1,4,6,4,1), (0,0,0,0,0), (0,0,0,0,0), (0,0,0,0,0), (0,0,0,0,0)],
    ![(0,0,0,0,0), (2640,10864,16755,11478,2947), (144,536,741,450,101),
      (112,488,795,574,155), (288,1232,1974,1404,374)],
    ![(16,64,96,64,16), (0,0,0,0,0), (4,13,15,7,1), (0,0,0,0,0), (4,16,24,16,4)]]

def data : Table 20 14 where
  points := points
  forms := forms
  mask := Fourteen.onFace
  row := 16
  col := 13
  weight := (32,112,138,68,10)

abbrev fixedEntries := data.fixedEntries

end LimitFamily
end Fourteen
end
end

/- Original endpoints: Fourteen.Ridges -/
section
set_option autoImplicit false
noncomputable section
namespace Fourteen
variable {p : Fin 14 → Vec} {L : Fin 20 → Form} (h : Pattern p L)
include h
theorem Pattern.seven : Seven p := by
  sorry

end Fourteen
end
end

/- Original endpoints: Fourteen.Rigidity -/
section
set_option autoImplicit false
noncomputable section
namespace Fourteen
theorem rigidity {p : Fin 14 → Vec} {L : Fin 20 → Form} (h : Pattern p L) :
    0 < ratio p L ∧ ratio p L ^ 2 + ratio p L = 1 := by
  sorry

end Fourteen
end
end

/- Original endpoints: Fourteen.Obstruction -/
section
set_option autoImplicit false
noncomputable section
namespace Fourteen
theorem forced_value {p : Fin 14 → Vec} {L : Fin 20 → Form} (h : Pattern p L) :
    2 * ratio p L + 1 = Real.sqrt 5 := by
  sorry

end Fourteen
end
end

/- Original endpoints: Fourteen.Real -/
section
set_option autoImplicit false
noncomputable section
namespace Fourteen
theorem field_model :
    ∃ (p : Fin 14 → Point) (L : Fin 20 → Form), Pattern (hom ∘ p) L ∧
      ∀ (K : Subfield ℝ), Real.sqrt 5 ∈ K → ∀ i k, p i k ∈ K := by
  sorry

end Fourteen
end
end

/- Original endpoints: Fourteen.Transfer -/
section
set_option autoImplicit false
noncomputable section
open NonrationalFourPolytopes
namespace Fourteen
namespace Transfer
variable {p : Fin 14 → Point} {L : Fin 20 → Form}
theorem vertex_set (h : Pattern (hom ∘ p) L) :
    IsVertexSet (vertices p) ∧ (vertices p).card = 14 := by
  sorry

theorem pattern_transfer (h : Pattern (hom ∘ p) L) {W : Finset Point}
    (e : Faces (vertices p) ≃o Faces W) :
    ∃ (w : Fin 14 → Point) (M : Fin 20 → Form), (∀ i, w i ∈ W) ∧ Pattern (hom ∘ w) M := by
  sorry

end Transfer
end Fourteen
end
end

/- Original endpoints: Fourteen.Solution -/
section
set_option autoImplicit false
namespace NonrationalFourPolytopes
/-- A nonrational four-polytope with fourteen vertices. -/
theorem fourteen : 14 ∈ vertexCounts := by
  sorry

end NonrationalFourPolytopes
end

/- Original endpoints: Fourteen.Field -/
section
set_option autoImplicit false
noncomputable section
open NonrationalFourPolytopes
namespace Fourteen
/-- The exact field of realization of one fixed fourteen-vertex
combinatorial type, simultaneously for every subfield of the reals. -/
theorem exact_field :
    ∃ V : Finset Point, IsVertexSet V ∧ V.card = 14 ∧
      ∀ K : Subfield ℝ, DefinedOver V K ↔ Real.sqrt 5 ∈ K := by
  sorry

end Fourteen
end
end

/- Original endpoints: Fourteen.ThirteenRidges -/
section
set_option autoImplicit false
noncomputable section
namespace Thirteen
open Fourteen
variable {p : Fin 13 → Vec} {L : Fin 21 → Form} (h : Pattern p L)
include h
theorem Pattern.seven : Seven (p ∘ slot) := by
  sorry

end Thirteen
end
end

/- Original endpoints: Fourteen.ThirteenObstruction -/
section
set_option autoImplicit false
noncomputable section
namespace Thirteen
open Fourteen
theorem forced_value {p L} (h : Pattern p L) : 2 * ratio p L + 1 = Real.sqrt 5 := by
  sorry

theorem field_of_points {p L} (h : Pattern p L) (K : Subfield ℝ)
    (hp : ∀ i k, p i k ∈ K) : Real.sqrt 5 ∈ K := by
  sorry

end Thirteen
end
end

/- Original endpoints: Fourteen.ThirteenTransfer -/
section
set_option autoImplicit false
noncomputable section
open NonrationalFourPolytopes
namespace Thirteen.Transfer
open Fourteen
variable {p : Fin 13 → Point} {L : Fin 21 → Form}
theorem vertex_set (h : Thirteen.Pattern (hom ∘ p) L) :
    IsVertexSet (vertices p) ∧ (vertices p).card = 13 := by
  sorry

theorem pattern_transfer (h : Thirteen.Pattern (hom ∘ p) L) {W : Finset Point}
    (e : Faces (vertices p) ≃o Faces W) :
    ∃ (w : Fin 13 → Point) (M : Fin 21 → Form), (∀ i, w i ∈ W) ∧
      Thirteen.Pattern (hom ∘ w) M := by
  sorry

end Thirteen.Transfer
end
end

/- Original endpoints: Fourteen.ThirteenReal -/
section
set_option autoImplicit false
noncomputable section
namespace Thirteen
open Fourteen
theorem field_model :
    ∃ (p : Fin 13 → Point) (L : Fin 21 → Form), Pattern (hom ∘ p) L ∧
      ∀ (K : Subfield ℝ), Real.sqrt 5 ∈ K → ∀ i k, p i k ∈ K := by
  sorry

end Thirteen
end
end

/- Original endpoints: Fourteen.ThirteenSolution -/
section
set_option autoImplicit false
noncomputable section
open NonrationalFourPolytopes Fourteen
namespace Thirteen
theorem exact_field :
    ∃ V : Finset Point, IsVertexSet V ∧ V.card = 13 ∧
      ∀ K : Subfield ℝ, DefinedOver V K ↔ Real.sqrt 5 ∈ K := by
  sorry

end Thirteen
namespace NonrationalFourPolytopes
theorem thirteen : 13 ∈ vertexCounts := by
  sorry

/-- Can the upper bound be reduced from $15$ to $14$ or fewer? -/
theorem firsching_four.variants.upper : ∃ n ≤ 14, n ∈ vertexCounts := by
  sorry

end NonrationalFourPolytopes
end
end

/- Original endpoints: Fourteen.RankInstances -/
section
set_option autoImplicit false
noncomputable section
namespace Fourteen.Support
open scoped Classical
theorem minimum13 (K : Subfield ℝ) :
    IsLeast (ranks Thirteen.onFace K) (if Real.sqrt 5 ∈ K then 5 else 6) := by
  sorry

theorem minimum14 (K : Subfield ℝ) :
    IsLeast (ranks Fourteen.onFace K) (if Real.sqrt 5 ∈ K then 5 else 6) := by
  sorry

end Fourteen.Support
end
end

/- Original endpoints: Fourteen.MenuInstances -/
section
set_option autoImplicit false
noncomputable section
namespace Fourteen.Menu
open StructureCompetition
/-- The fixed error and intrinsic advantage are zero over fields containing `√5` and
one over every other real subfield. Two strategies already give zero error. -/
theorem scores14 (K : Subfield ℝ) :
    W (strategy 14 K) targets14 1 = value K ∧
    W (strategy 14 K) targets14 2 = 0 ∧
    W_inf (strategy 14 K) targets14 = 0 ∧
    Gamma (strategy 14 K) targets14 = value K := by
  sorry

theorem scores13 (K : Subfield ℝ) :
    W (strategy 13 K) targets13 1 = value K ∧
    W (strategy 13 K) targets13 2 = 0 ∧
    W_inf (strategy 13 K) targets13 = 0 ∧
    Gamma (strategy 13 K) targets13 = value K := by
  sorry

end Fourteen.Menu
end
end

/- Original endpoints: Fourteen.ThirteenLimit -/
section
set_option autoImplicit false
noncomputable section
open Filter Topology
open Fourteen
namespace Thirteen
open Fourteen.LimitFamily (asForm)
/-- Both rational factors converge, with exactly one prescribed zero approached
through positive values. The other positive entries remain at least one. -/
theorem approximants :
    ∃ (p : ℕ → Fin 13 → Vec) (v : ℕ → Fin 21 → Vec)
      (p₀ : Fin 13 → Vec) (v₀ : Fin 21 → Vec),
      (∀ n, (∀ i k, ∃ r : ℚ, (r : ℝ) = p n i k) ∧
        (∀ f k, ∃ r : ℚ, (r : ℝ) = v n f k) ∧
        LimitFamily.fixedEntries (p n) (v n) ∧ 0 < asForm (v n 3) (p n 12)) ∧
      Tendsto p atTop (𝓝 p₀) ∧ Tendsto v atTop (𝓝 v₀) ∧
      Tendsto (fun n ↦ asForm (v n 3) (p n 12)) atTop (𝓝 0) ∧
      Thirteen.Pattern p₀ (asForm ∘ v₀) := by
  sorry

end Thirteen
end
end

/- Original endpoints: Fourteen.Limit -/
section
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace Fourteen
open LimitFamily
/-- Both rational factors converge, with exactly one prescribed zero approached
through positive values. The other positive entries remain at least one. -/
theorem approximants :
    ∃ (p : ℕ → Fin 14 → Vec) (v : ℕ → Fin 20 → Vec)
      (p₀ : Fin 14 → Vec) (v₀ : Fin 20 → Vec),
      (∀ n, RatVec (p n) ∧
        (∀ f k, ∃ r : ℚ, (r : ℝ) = v n f k) ∧
        LimitFamily.fixedEntries (p n) (v n) ∧ 0 < asForm (v n 16) (p n 13)) ∧
      Tendsto p atTop (𝓝 p₀) ∧ Tendsto v atTop (𝓝 v₀) ∧
      Tendsto (fun n ↦ asForm (v n 16) (p n 13)) atTop (𝓝 0) ∧
      Fourteen.Pattern p₀ (asForm ∘ v₀) := by
  sorry

end Fourteen
end
end

/- Original endpoints: NonrationalPaperEndpoints -/
section
set_option autoImplicit false
noncomputable section
namespace NonrationalPaper
open Fourteen NonrationalFourPolytopes StructureCompetition
theorem rigidity13 {p : Fin 13 → Vec} {L : Fin 21 → Form} (h : Thirteen.Pattern p L) :
    0 < Thirteen.ratio p L ∧ Thirteen.ratio p L ^ 2 + Thirteen.ratio p L = 1 := by
  sorry

theorem descent14 {p : Fin 14 → Vec} {L : Fin 20 → Form} (h : Fourteen.Pattern p L)
    (K : Subfield ℝ) (hp : ∀ i k, p i k ∈ K) : Real.sqrt 5 ∈ K := by
  sorry

/-- The additional rank-five integer product claim in the published Theorem 4.1. -/
theorem integer_repair13 :
    ∃ (p : Fin 13 → Fin 5 → ℤ) (L : Fin 21 → Fin 5 → ℤ),
      let M : Matrix (Fin 21) (Fin 13) ℝ := fun f i ↦ (Integral.product (L f) (p i) : ℝ)
      M.rank = 5 ∧ M 3 12 = 1 ∧ Thirteen.onFace 3 12 = true ∧
      ∀ f i, ¬ (f = 3 ∧ i = 12) →
        if Thirteen.onFace f i then M f i = 0 else 0 < M f i := by
  sorry

theorem integer_repair14 :
    ∃ (p : Fin 14 → Fin 5 → ℤ) (L : Fin 20 → Fin 5 → ℤ),
      let M : Matrix (Fin 20) (Fin 14) ℝ := fun f i ↦ (Integral.product (L f) (p i) : ℝ)
      M.rank = 5 ∧ M 16 13 = 2 ∧ Fourteen.onFace 16 13 = true ∧
      ∀ f i, ¬ (f = 16 ∧ i = 13) →
        if Fourteen.onFace f i then M f i = 0 else 0 < M f i := by
  sorry

end NonrationalPaper
namespace NonrationalPaper
open Fourteen NonrationalFourPolytopes StructureCompetition
open Fourteen.Menu
theorem menu_all_budgets13 (K : Subfield ℝ) :
    W_inf (strategy 13 K) targets13 = 0 ∧ ∀ j, 2 ≤ j → W (strategy 13 K) targets13 j = 0 := by
  sorry

theorem menu_all_budgets14 (K : Subfield ℝ) :
    W_inf (strategy 14 K) targets14 = 0 ∧ ∀ j, 2 ≤ j → W (strategy 14 K) targets14 j = 0 := by
  sorry

theorem menu_same_vertices13 (K : Subfield ℝ) :
    ∃ (a b : Config 13 K) (σ : Equiv.Perm (Fin 13)), a.val ≠ b.val ∧ b.val = a.val ∘ σ ∧
      Transfer.vertices b.val = Transfer.vertices a.val ∧ IsVertexSet (Transfer.vertices a.val) ∧
      (Transfer.vertices a.val).card = 13 ∧ targets13 ⊆ strategy 13 K a ∪ strategy 13 K b := by
  sorry

theorem menu_same_vertices14 (K : Subfield ℝ) :
    ∃ (a b : Config 14 K) (σ : Equiv.Perm (Fin 14)), a.val ≠ b.val ∧ b.val = a.val ∘ σ ∧
      Transfer.vertices b.val = Transfer.vertices a.val ∧ IsVertexSet (Transfer.vertices a.val) ∧
      (Transfer.vertices a.val).card = 14 ∧ targets14 ⊆ strategy 14 K a ∪ strategy 14 K b := by
  sorry

end NonrationalPaper
end
end

