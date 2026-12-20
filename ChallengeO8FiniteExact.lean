module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Pi.Wallis
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Real.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Order.Filter.Finite
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.Order.MonotoneConvergence
@[expose] public section

/-! Original source block MAISO8PureMask -/
section
open scoped BigOperators
namespace MAIS.O8PureMask
variable {ι : Type*} [Fintype ι]
noncomputable def active (z : ι → ℝ) : Finset ι :=
  (Finset.univ.filter fun i => 0 < z i)
end MAIS.O8PureMask
end

/-! Original source block CoinLine -/
section
open MAIS.O8PureMask
noncomputable section
namespace MAIS.CoinLine
abbrev Point := ℝ × ℝ
abbrev Hidden := ℝ × ℝ × ℝ
abbrev Net (m : ℕ) := Fin m → ℝ × Hidden
variable {L m : ℕ}
def train (i : Fin L) : Point := ((i.val : ℝ), (L : ℝ))
def probe (L : ℕ) : Point := ((((L + 1) / 2 : ℕ) : ℝ), 0)
def ip (x y : Point) : ℝ := 1 + x.1 * y.1 + x.2 * y.2
def gate (u : Hidden) (x : Point) : ℝ := u.1 + u.2.1 * x.1 + u.2.2 * x.2
def z (u : Hidden) (i : Fin L) : ℝ := gate u (train i)
def mask (L : ℕ) (u : Hidden) := active (z (L := L) u)
def term (S : Net m) (j : Fin m) (x : Point) : ℝ :=
  (S j).1 * max (gate (S j).2 x) 0
def f (S : Net m) (x : Point) : ℝ := ∑ j, term S j x
def beta (S : Net m) (i : Fin L) : ℝ :=
  1 / ((L : ℝ) * (1 + Real.exp (f S (train i))))
/-- Every active point has y = 1 and ω = 1 / L. The strict mask omits ties. -/
def step (L : ℕ) (η : ℝ) (S : Net m) : Net m := fun j =>
  let u := (S j).2
  let a := (S j).1
  let K := mask L u
  (a + η * ∑ i ∈ K, beta S i * z u i,
   u.1 + η * a * ∑ i ∈ K, beta S i,
   u.2.1 + η * a * ∑ i ∈ K, beta S i * (train i).1,
   u.2.2 + η * a * ∑ i ∈ K, beta S i * (train i).2)
def recruited (L : ℕ) (S : Net m) : Prop :=
  ∃ (j : Fin m) (i : Fin L), 0 < (S j).1 ∧ 0 < z (S j).2 i
def dead (L : ℕ) (S : Net m) : Prop :=
  ∀ (j : Fin m) (i : Fin L), z (S j).2 i ≤ 0
variable {η : ℝ} {S : Net m}
end MAIS.CoinLine
end

/-! Original source block MixedCoin -/
section
noncomputable section
open MAIS.O8PureMask
namespace MAIS.CoinLine.Mixed
abbrev Datum (L : ℕ) := Fin L × Fin L
abbrev Row := ℝ × Hidden
variable {L m : ℕ} {ε η : ℝ} {S : Net m}
def c (i : Datum L) : ℕ := L - i.1.val
def p (i : Datum L) : ℕ := if i.2.val < c i then i.2.val else i.2.val + 1
def x (i : Datum L) : Point := ((p i : ℝ), (c i : ℝ))
def label (i : Datum L) : ℝ := if p i < c i then 1 else -1
def weight (ε : ℝ) (i : Datum L) : ℝ :=
  (if i.1.val = 0 then (1 - ε) / L else 0) + ε / (L : ℝ)^2
def B (L : ℕ) : ℝ := 2 * (L : ℝ) + 1
def minWeight (L : ℕ) (ε : ℝ) : ℝ := ε / (L : ℝ)^2
def residual (ε : ℝ) (S : Net m) (i : Datum L) : ℝ :=
  weight ε i / (1 + Real.exp (label i * f S (x i)))
def g (u : Hidden) (i : Datum L) := gate u (x i)
def live (L : ℕ) (u : Hidden) := active (g (L := L) u)
def update (L : ℕ) (ε η : ℝ) (S : Net m) : Net m := fun j =>
  let u := (S j).2
  let a := (S j).1
  let K := live L u
  let w := fun i : Datum L => residual ε S i * label i
  (a + η * ∑ i ∈ K, w i * g u i,
   u.1 + η * a * ∑ i ∈ K, w i,
   u.2.1 + η * a * ∑ i ∈ K, w i * (x i).1,
   u.2.2 + η * a * ∑ i ∈ K, w i * (x i).2)
end MAIS.CoinLine.Mixed
end

/-! Original source block BasinShape -/
section
noncomputable section
open MAIS.O8PureMask
namespace MAIS.CoinLine.Mixed
variable {L m : ℕ} {ε η s d : ℝ} {u : Hidden} {q : Row} {S : Net m}
def off (L : ℕ) (u : Hidden) : Prop := ∀ i : Datum L, g u i ≤ 0
def ratio (u : Hidden) (i k : Datum L) := g u i * g u k / ip (x i) (x k)
/-- d = A_c, i.e. positive root of the *attained* maximum over J × J. -/
structure Critical (L : ℕ) (u : Hidden) (d : ℝ) : Prop where
  pos : 0 < d
  bound : ∀ i ∈ live L u, ∀ k ∈ live L u, ratio u i k ≤ d^2
  hit : ∃ i ∈ live L u, ∃ k ∈ live L u, ratio u i k = d^2
structure Pure (L : ℕ) (q : Row) (s d : ℝ) : Prop where
  crit : Critical L q.2 d
  same : ∀ i ∈ live L q.2, label i = s
  gap : 0 < -s * q.1 - d
def Basin (L : ℕ) (S : Net m) : Prop :=
  ∀ j, off L (S j).2 ∨ ∃ s d, Pure L (S j) s d
/-- Invariant data, fixed once per initially live row. -/
structure Shape (L : ℕ) where
  y : ℝ
  δ : ℝ
  r : Datum L → ℝ
  sign : y^2 = 1
  gap : 0 < δ
  nn : ∀ i, 0 ≤ r i
  pure : ∀ i, 0 < r i → label i = y
  gram : ∀ i k, r i * r k ≤ ip (x i) (x k)
def Tracks (P : Shape L) (q : Row) : Prop :=
  0 < -P.y * q.1 ∧ ∀ i, g q.2 i ≤ P.r i * (-P.y * q.1 - P.δ)
variable {P : Shape L}
end MAIS.CoinLine.Mixed
end

/-! Original source block BasinInvariant -/
section
noncomputable section
open MAIS.O8PureMask
namespace MAIS.CoinLine.Mixed
variable {L m : ℕ} {ε η : ℝ} {S : Net m} {j : Fin m} {P : Shape L}
structure Valid (L : ℕ) (ε η : ℝ) : Prop where
  length : 0 < L
  eps : 0 < ε
  upper : ε ≤ 1
  pos : 0 < η
  small : η * B L < 1
end MAIS.CoinLine.Mixed
end

/-! Original source block Freeze -/
section
noncomputable section
namespace MAIS.CoinLine.Mixed
open MAIS.O8PureMask
variable {L m : ℕ} {ε η s d : ℝ} {S : Net m} {j : Fin m} {P : Shape L}
def evolve (L : ℕ) (ε η : ℝ) (S : Net m) : ℕ → Net m :=
  Nat.rec S (fun _ X => update L ε η X)
def norm₂ (u : Hidden) : ℝ := Real.sqrt (u.1^2 + u.2.1^2 + u.2.2^2)
end MAIS.CoinLine.Mixed
end

/-! Original source block OneStep -/
section
open MAIS.O8PureMask
noncomputable section
namespace MAIS.CoinLine
variable {L m : ℕ} {S : Net m} {η : ℝ}
-- Preserve the exact original module-local proof name after combining definitions.
theorem Large._proof_1 : Nat.AtLeastTwo ((1 : ℕ) + 1) :=
  @Nat.instAtLeastTwoHAddOfNat (1 : ℕ) (@Nat.instNeZeroSucc (0 : ℕ))
set_option linter.auxLemma false in
def Large (L : ℕ) (η : ℝ) : Prop :=
  (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast Large._proof_1)) *
    (L : ℝ) / Real.sqrt (1 + (L : ℝ)^2) ≤ η
end MAIS.CoinLine
end

/-! Original source block Recruitment -/
section
noncomputable section
open Filter
namespace MAIS.CoinLine
variable {L m : ℕ} {η : ℝ} {T : ℕ → Net m} {j : Fin m}
def run (L : ℕ) (η : ℝ) (S : Net m) : ℕ → Net m :=
  Nat.rec S (fun _ X => step L η X)
end MAIS.CoinLine
end

/-! Original source block OneUpdateLaw -/
section
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace MAIS.CoinLine
variable {L m : ℕ} {η : ℝ}
def success (m L : ℕ) (η : ℝ) (n : ℕ) : Set (Net m) :=
  {S | 0 < f (run L η S n) (probe L)}
end MAIS.CoinLine
end

/-! Original source block FreezeEvents -/
section
noncomputable section
open MeasureTheory
namespace MAIS.CoinLine.Mixed
variable {L m : ℕ} {ε η s d : ℝ} {S : Net m} {j : Fin m} {q : Row}
def late (m L : ℕ) (ε η : ℝ) (K : ℕ) : Set (Net m) :=
  {S | Basin L S ∧ ∃ j, ¬off L (evolve L ε η S K j).2}
end MAIS.CoinLine.Mixed
end

/-! Original source block GaussianRow -/
section
noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal
namespace MAIS.CoinLine.Mixed
abbrev γ (v : ℝ≥0) := gaussianReal 0 v
abbrev hiddenLaw (v : ℝ≥0) := (γ v).prod ((γ v).prod (γ v))
abbrev rowLaw (v : ℝ≥0) := (γ v).prod (hiddenLaw v)
variable {v : ℝ≥0} {D : ℝ}
end MAIS.CoinLine.Mixed
end

/-! Original source block GaussianFreeze -/
section
noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal symmDiff
namespace MAIS.CoinLine.Mixed
abbrev initial (m : ℕ) (v : ℝ≥0) : Measure (Net m) :=
  Measure.pi fun _ : Fin m => rowLaw v
variable {m L K : ℕ} {ε η : ℝ} {S : Net m}
def selected (m L : ℕ) (ε η : ℝ) (n : ℕ) : Set (Net m) :=
  {S | Basin L S ∧ 0 < f (evolve L ε η S n) (probe L)}
def finalSelection (m L : ℕ) (ε η : ℝ) : Set (Net m) :=
  {S | Basin L S ∧ ∃ k, ∀ n ≥ k, 0 < f (evolve L ε η S n) (probe L)}
end MAIS.CoinLine.Mixed
end

/-! Original source block RatioIntegral -/
section
open Filter MeasureTheory Real Set
open scoped Topology
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry
def radial (z : ℝ) := ((1 + z^2)^2)⁻¹
end MAIS.CoinLine.Mixed.Geometry
end

/-! Original source block RatioLaw -/
section
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry
variable {v : ℝ≥0} {F : Set Hidden} {I : Set ℝ}
def cone (F : Set Hidden) := ∀ (c : ℝ), 0 < c → ∀ u : Hidden, c • u ∈ F ↔ u ∈ F
def ratios (F : Set Hidden) (I : Set ℝ) : Set Row :=
  {q | q.2 ∈ F ∧ q.1 / norm₂ q.2 ∈ I}
end MAIS.CoinLine.Mixed.Geometry
end

/-! Original source block Dominance -/
section
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry
def dominant : Set Row := {q | q.1 ≠ 0 ∧ (norm₂ q.2)^2 ≤ (31/32:ℝ)*q.1^2}
end MAIS.CoinLine.Mixed.Geometry
end

/-! Original source block GridPhysical -/
section
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry
def tilt (s : ℝ) (u : Hidden) := s*(u.2.2-u.2.1)
def lock (q : Row) (s : ℝ) :=
  (s = 1 ∨ s = -1) ∧ 0 < s*q.1 ∧ 0 < tilt s q.2 ∧
  norm₂ q.2 ^ 2 ≤ 81 * tilt s q.2 ^ 2 ∧
  -81 * tilt s q.2 ^ 2 ≤ norm₂ q.2 ^ 2 - q.1^2 ∧
  norm₂ q.2 ^ 2 - q.1^2 ≤ tilt s q.2 ^ 2 / 8
def supplement : Set Row := {q | (∃ s d, Pure 4 q s d) ∨ ∃ s, lock q s}
variable {q : Row} {t s d : ℝ}
end MAIS.CoinLine.Mixed.Geometry
end

/-! Original source block Drift -/
section
open Real
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry
variable {m L : ℕ} {S : Net m} {j : Fin m} {ε η s : ℝ}
def ctrl (L : ℕ) (ε : ℝ) (S : Net m) (j : Fin m) :=
  ∑ i ∈ live L (S j).2, residual ε S i
end MAIS.CoinLine.Mixed.Geometry
end

/-! Original source block RowMotion -/
section
open Real
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry
variable {m L : ℕ} {S : Net m} {j : Fin m} {ε η s : ℝ} {r q : Row}
def A (s : ℝ) (q : Row) := s*q.1
end MAIS.CoinLine.Mixed.Geometry
end

/-! Original source block MixTerminal -/
section
open Real Filter Topology
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry
variable {m L : ℕ} {S : Net m} {j : Fin m} {ε η s : ℝ} {r q : Row}
variable {z μ ω : ℝ} {a : Datum L}
variable {D : ℕ → Net m} {K : Finset (Fin m)} {σ : Fin m → ℝ} {C : ℝ}
def Stable (Y : ℕ → ℝ) :=
  (∀ᶠ n in atTop, 0 < Y n) ∨ (∀ᶠ n in atTop, Y n ≤ 0)
def Decides (L : ℕ) (D : ℕ → Net m) := Stable (fun n => f (D n) (probe L))
end MAIS.CoinLine.Mixed.Geometry
end

/-! Original source block RayChecks -/
section
namespace MAIS.CoinLine.Mixed.Ray
variable {L : ℕ}
def h (L : ℕ) : ℤ := ((L+1)/2 : ℕ)
def sign (s : Bool) : ℤ := if s then 1 else -1
def zed (s : Bool) (i j : Datum L) : ℤ :=
  sign s * ((h L - p j)*(c i : ℤ) + ((p i : ℤ) - h L)*c j)
def rel (s : Bool) (i j : Datum L) : ℤ := max (zed s i j) 0
def sgn (j : Datum L) : ℤ := if p j < c j then 1 else -1
def A (s : Bool) (i : Datum L) : ℤ :=
  (L:ℤ) * ∑ j : Datum L, if j.1.val = 0 then rel s i j else 0
def C (s : Bool) (i : Datum L) : ℤ :=
  ∑ j : Datum L, sgn j * rel s i j
end MAIS.CoinLine.Mixed.Ray
end

/-! Original source block RayLink -/
section
open Finset
noncomputable section
namespace MAIS.CoinLine.Mixed.Ray
variable {L : ℕ} {u : Hidden} {ε : ℝ}
def exceptional (L : ℕ) : Finset ℚ :=
  (univ.filter fun t : Bool × Datum L => 0 < A t.1 t.2 ∧ C t.1 t.2 ≤ 0).image
    fun t => (A t.1 t.2 : ℚ)/(A t.1 t.2 - C t.1 t.2)
def supported (L : ℕ) : Prop := L = 4 ∨ L = 5 ∨ L = 8 ∨ L = 16
end MAIS.CoinLine.Mixed.Ray
end

/-! Original source block MaskExtension -/
section
noncomputable section
open Set
namespace MAIS.CoinLine.Chamber
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
abbrev Pattern (m : ℕ) (ι : Type*) := Fin m → Finset ι
variable (X : ι → Point) (Y W : ι → ℝ) (η : ℝ) (K : Pattern m ι)
end MAIS.CoinLine.Chamber
end

/-! Original source block NoTies -/
section
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal
namespace MAIS.CoinLine
variable {m L : ℕ} {v : ℝ≥0}
def clean (S : Net m) (x : Point) : Prop :=
  (∀ j, (S j).1 ≠ 0 ∧ (S j).2.1 ≠ 0 ∧ (S j).2.2.1 ≠ 0 ∧
    (S j).2.2.2 ≠ 0 ∧ gate (S j).2 x ≠ 0) ∧
  (f S x = 0 → ∀ j, gate (S j).2 x < 0)
end MAIS.CoinLine
end

/-! Original source block SingleVerdict -/
section
open MeasureTheory Real Filter
open scoped NNReal
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry
variable {m L : ℕ} {S : Net m} {ε η : ℝ} {D : ℕ → Net m}
def EventuallyOne (L : ℕ) (D : ℕ → Net m) :=
  ∀ᶠ n in atTop, ∀ i j, ¬ off L (D n i).2 → ¬ off L (D n j).2 → i = j
def PersistentSign (L : ℕ) (D : ℕ → Net m) :=
  ∀ j, (∀ᶠ n in atTop, ¬off L (D n j).2) →
    (∀ᶠ n in atTop, 0 < (D n j).1) ∨ (∀ᶠ n in atTop, (D n j).1 < 0)
end MAIS.CoinLine.Mixed.Geometry
end

/-! Original source block StrictUnion -/
section
open MeasureTheory Real Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry
variable {v : ℝ≥0}
def strictUnion : Set Row :=
  {q | (∀ i : Datum 4, g q.2 i < 0) ∨ q ∈ dominant ∨ q ∈ supplement}
def strictEvent (m : ℕ) : Set (Net m) := {S | ∀ j, S j ∈ strictUnion}
end MAIS.CoinLine.Mixed.Geometry
end

/-! Original source block StrictDecision -/
section
noncomputable section
open Filter MeasureTheory Set
open scoped NNReal
namespace MAIS.CoinLine
variable {m L : ℕ} {v : ℝ≥0} {η : ℝ} {S : Net m}
def reject (L : ℕ) (S : Net m) : Prop :=
  (∀ j (i : Fin L), z (S j).2 i < 0) ∧
  (f S (probe L) < 0 ∨ ∀ j, gate (S j).2 (probe L) < 0)
def result (L : ℕ) (b : Bool) (S : Net m) : Prop :=
  if b then 0 < f S (probe L) else reject L S
def outcome (m L : ℕ) (η : ℝ) (b : Bool) : Set (Net m) :=
  if b then ⋃ n, success m L η n else (⋃ n, success m L η n)ᶜ
end MAIS.CoinLine
end

/-! Original source block RationalExp -/
section
open Filter
open scoped Topology
namespace MAIS.CoinLine.Cert
def expFloor (n : ℕ) (x : ℚ) : ℚ :=
  if n = 0 then 0 else (max 0 (1 + x/n))^n
def floorRes (n : ℕ) (x : ℚ) : ℚ :=
  expFloor n (-x) / (1 + expFloor n (-x))
def ceilRes (n : ℕ) (x : ℚ) : ℚ := 1 - floorRes n (-x)
end MAIS.CoinLine.Cert
end

/-! Original source block RationalBox -/
section
open Filter
open scoped Topology
namespace MAIS.CoinLine.Cert
structure Box where
  l : ℚ
  r : ℚ
deriving Repr
namespace Box
def const (q : ℚ) : Box := ⟨q,q⟩
def plus (a b : Box) : Box := ⟨a.l + b.l,a.r + b.r⟩
def size (a : Box) : ℚ := max |a.l| |a.r|
def err (a b : Box) : ℚ := (a.r - a.l) * size b + |a.l| * (b.r-b.l)
def times (a b : Box) : Box := ⟨a.l*b.l - err a b,a.l*b.l + err a b⟩
def relu (a : Box) : Box := ⟨max a.l 0,max a.r 0⟩
def logi (n : ℕ) (a : Box) : Box := ⟨floorRes n a.r,ceilRes n a.l⟩
def sum {ι : Type*} (s : Finset ι) (f : ι → Box) : Box :=
  ⟨∑ i ∈ s, (f i).l, ∑ i ∈ s, (f i).r⟩
def Holds (a : Box) (x : ℝ) : Prop := a.l ≤ x ∧ x ≤ a.r
def Narrows (a : ℕ → Box) (x : ℝ) : Prop :=
  Tendsto (fun n => ((a n).l : ℝ)) atTop (𝓝 x) ∧
  Tendsto (fun n => ((a n).r : ℝ)) atTop (𝓝 x)
variable {a b : Box} {x y : ℝ} {u v : ℕ → Box}
end Box
end MAIS.CoinLine.Cert
end

/-! Original source block IntervalNet -/
section
open Filter
open scoped Topology
namespace MAIS.CoinLine.Cert
open Box
abbrev Row := Box × Box × Box × Box
abbrev State (m : ℕ) := Fin m → Row
abbrev Input := ℚ × ℚ
variable {m L : ℕ} {η : ℝ} {S : Net m} {B : State m} {U : ℕ → State m}
def data (i : Fin L) : Input := (i.val,L)
def proxy (L : ℕ) : Input := (((L+1)/2 : ℕ),0)
def HoldsNet (B : State m) (S : Net m) : Prop :=
  ∀ j, (B j).1.Holds (S j).1 ∧ (B j).2.1.Holds (S j).2.1 ∧
    (B j).2.2.1.Holds (S j).2.2.1 ∧ (B j).2.2.2.Holds (S j).2.2.2
def NarrowsNet (U : ℕ → State m) (S : Net m) : Prop :=
  ∀ j, Narrows (fun n => (U n j).1) (S j).1 ∧ Narrows (fun n => (U n j).2.1) (S j).2.1 ∧
    Narrows (fun n => (U n j).2.2.1) (S j).2.2.1 ∧ Narrows (fun n => (U n j).2.2.2) (S j).2.2.2
def gBox (u : Row) (x : Input) : Box :=
  (u.2.1.plus (u.2.2.1.times (const x.1))).plus (u.2.2.2.times (const x.2))
def fBox (B : State m) (x : Input) : Box :=
  Box.sum Finset.univ fun j => (B j).1.times (gBox (B j) x).relu
def bBox (n : ℕ) (B : State m) (i : Fin L) : Box :=
  (const (1 / (L : ℚ))).times ((fBox B (data i)).logi n)
def advance (n : ℕ) (H : Box) (B : State m) (K : Chamber.Pattern m (Fin L)) : State m :=
  fun j =>
    let u := B j
    let w := H.times u.1
    (u.1.plus (H.times (Box.sum (K j) fun i => (bBox n B i).times (gBox u (data i)))),
     u.2.1.plus (w.times (Box.sum (K j) fun i => bBox n B i)),
     u.2.2.1.plus (w.times (Box.sum (K j) fun i => (bBox n B i).times (const (data i).1))),
     u.2.2.2.plus (w.times (Box.sum (K j) fun i => (bBox n B i).times (const (data i).2))))
def chosen (L : ℕ) (B : State m) : Chamber.Pattern m (Fin L) :=
  fun j => Finset.univ.filter fun i => 0 < (gBox (B j) (data i)).l
def clear (L : ℕ) (B : State m) : Bool :=
  decide (∀ j (i : Fin L), 0 < (gBox (B j) (data i)).l ∨ (gBox (B j) (data i)).r < 0)
end MAIS.CoinLine.Cert
end

/-! Original source block RationalTest -/
section
open Filter MeasureTheory Set
open scoped NNReal
namespace MAIS.CoinLine.Cert
open Box
variable {m L : ℕ} {η : ℝ} {S : Net m} {B : State m} {U : ℕ → State m}
def test (L : ℕ) (b : Bool) (B : State m) : Bool :=
  if b then decide (0 < (fBox B (proxy L)).l)
  else decide ((∀ j (i : Fin L), (gBox (B j) (data i)).r < 0) ∧
    ((fBox B (proxy L)).r < 0 ∨ ∀ j, (gBox (B j) (proxy L)).r < 0))
def certify (L : ℕ) (b : Bool) (n : ℕ) (H : Box) : ℕ → State m → Bool
  | 0,B => test L b B
  | t+1,B => test L b B || (clear L B && certify L b n H t (advance n H B (chosen L B)))
end MAIS.CoinLine.Cert
end

/-! Original source block RationalDensity -/
section
open Filter Real ProbabilityTheory Finset
open scoped NNReal Topology
namespace MAIS.CoinLine.Cert
open Box
def piHi (n : ℕ) : ℚ :=
  2 * (∏ i ∈ range n, ((2:ℚ)*i+2)/(2*i+1)*((2*i+2)/(2*i+3))) * (1+1/(2*n+1))
def rootLo (n : ℕ) (q : ℚ) : ℚ :=
  (Nat.sqrt ⌊(n:ℚ)^2*q⌋₊ : ℚ)/n
def dLo (n : ℕ) (V a : Box) : ℚ :=
  if 0 < V.l then
    rootLo n (2*piHi n*V.r)⁻¹ * expFloor n (-a.size^2/(2*V.l))
  else 0
variable {v : ℝ≥0} {V a : Box} {x : ℝ}
end MAIS.CoinLine.Cert
end

/-! Original source block DyadicMass -/
section
open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology
namespace MAIS.CoinLine.Cert
open Box Mixed
def width (n : ℕ) : ℚ := 1 / 2^n
def tile (n : ℕ) (k : ℤ) : Box := ⟨(k:ℚ)/2^n, ((k:ℚ)+1)/2^n⟩
def window (n : ℕ) : Finset ℤ := Finset.Ico (-(2:ℤ)^n*n) (2^n*n)
variable {x : ℝ} {k : ℤ} {n : ℕ} {v : ℝ≥0} {V : Box}
def tileLo (n : ℕ) (V : Box) (k : ℤ) : ℚ := width n * dLo n V (tile n k)
end MAIS.CoinLine.Cert
end

/-! Original source block GridMass -/
section
open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology
namespace MAIS.CoinLine.Cert
open Box Mixed
abbrev RowKey := ℤ × ℤ × ℤ × ℤ
abbrev Key (m : ℕ) := Fin m → RowKey
variable {m n : ℕ} {S : Net m} {p : Key m} {v : ℝ≥0} {V : Box}
def grid (m n : ℕ) : Finset (Key m) :=
  Fintype.piFinset fun _ => window n ×ˢ (window n ×ˢ (window n ×ˢ window n))
def enclosure (n : ℕ) (p : Key m) : State m :=
  fun j => (tile n (p j).1,tile n (p j).2.1,tile n (p j).2.2.1,tile n (p j).2.2.2)
def lower (n : ℕ) (V : Box) (p : Key m) : ℚ :=
  ∏ j, tileLo n V (p j).1 * (tileLo n V (p j).2.1 *
    (tileLo n V (p j).2.2.1 * tileLo n V (p j).2.2.2))
end MAIS.CoinLine.Cert
end

/-! Original source block OracleMass -/
section
open Filter MeasureTheory
open scoped NNReal Topology
namespace MAIS.CoinLine.Cert
open Box Mixed
variable {m L n : ℕ} {v : ℝ≥0} {η : ℝ} {V H : Box} {b : Bool} {S : Net m}
def accepted (m L : ℕ) (b : Bool) (n : ℕ) (H : Box) : Finset (Key m) :=
  (grid m n).filter fun p => certify L b n H n (enclosure n p)
def reported (m L : ℕ) (b : Bool) (n : ℕ) (H V : Box) : ℚ :=
  ∑ p ∈ accepted m L b n H, lower n V p
end MAIS.CoinLine.Cert
end

/-! Original source block ComputeSelection -/
section
open Filter MeasureTheory
open scoped NNReal Topology
namespace MAIS.CoinLine.Cert
open Box Mixed
/-- Rational enclosure names. In addition to the numerical functions,
only erased proof terms are needed. A modulus is not required. -/
structure Names (a : ℕ → Box) (x : ℝ) : Prop where
  valid : ∀ n, (a n).Holds x
  shrinks : Narrows a x
variable {m L : ℕ} {v : ℝ≥0} {η : ℝ} {H U : ℕ → Box} {δ : ℚ}
def bracket (m L : ℕ) (H U : ℕ → Box) (n : ℕ) : Box :=
  let V := (U n).times (U n)
  ⟨reported m L true n (H n) V, 1 - reported m L false n (H n) V⟩
noncomputable def target (m L : ℕ) (η : ℝ) (v : ℝ≥0) : ℝ :=
  (initial m v).real (outcome m L η true)
def narrow (δ : ℚ) (a : Box) : Bool := decide (a.r - a.l < δ)
theorem found (hη : 0 < η) (hv : 0 < (v:ℝ)) (hh : Names H η)
    (hu : Names U (Real.sqrt v)) (m L : ℕ) (hδ : 0 < δ) :
    ∃ n, narrow δ (bracket m L H U n) = true := by sorry
/-- Executable least-stage search. Nat.find uses a decidable predicate,
testing the rational width; neither v nor η nor the target is an input. -/
def compute (m L : ℕ) (H U : ℕ → Box) (δ : ℚ)
    (h : ∃ n, narrow δ (bracket m L H U n) = true) : Box :=
  bracket m L H U (Nat.find h)
end MAIS.CoinLine.Cert
end

/-! Original source block FastSelection -/
section
open Filter MeasureTheory
open scoped NNReal Topology
namespace MAIS.CoinLine.Cert
open Box Mixed
def uniformKey (m : ℕ) (k : ℤ) : Key m := fun _ => (k,k,k,k)
def trials (m : ℕ) : Finset (Key m) :=
  {uniformKey m 5, uniformKey m (-6)}
def screened (m L : ℕ) (b : Bool) (n : ℕ) (H : Box) : Finset (Key m) :=
  (trials m).filter fun p => certify L b n H n (enclosure n p)
def pilot (m L : ℕ) (b : Bool) (n : ℕ) (H V : Box) : ℚ :=
  ∑ p ∈ screened m L b n H, lower n V p
def fast (m L : ℕ) (H U : ℕ → Box) (n : ℕ) : Box :=
  if n ≤ 4 then
    let V := (U n).times (U n)
    ⟨pilot m L true n (H n) V,1-pilot m L false n (H n) V⟩
  else bracket m L H U n
variable {m L : ℕ} {v : ℝ≥0} {η : ℝ} {H U : ℕ → Box} {δ : ℚ}
theorem fast_found (hη : 0 < η) (hv : 0 < (v:ℝ)) (hh : Names H η)
    (hu : Names U (Real.sqrt v)) (m L : ℕ) (hδ : 0 < δ) :
    ∃ n, narrow δ (fast m L H U n) = true := by sorry
def computeFast (m L : ℕ) (H U : ℕ → Box) (δ : ℚ)
    (h : ∃ n, narrow δ (fast m L H U n) = true) : Box :=
  fast m L H U (Nat.find h)
end MAIS.CoinLine.Cert
end

noncomputable section
open scoped Topology NNReal ENNReal BigOperators
open Set MeasureTheory Filter

theorem MAIS.CoinLine.finite_laws {v : NNReal} (m L : ℕ) (ε η : ℝ) (hv : v ≠ 0) (n : ℕ) :
  (MeasureTheory.Measure.map (fun S => MAIS.CoinLine.run L η S n)
          (MAIS.CoinLine.Mixed.initial m v)).AbsolutelyContinuous
      MeasureTheory.MeasureSpace.volume ∧
    (MeasureTheory.Measure.map (fun S => MAIS.CoinLine.Mixed.evolve L ε η S n)
          (MAIS.CoinLine.Mixed.initial m v)).AbsolutelyContinuous
      MeasureTheory.MeasureSpace.volume := by sorry

theorem MAIS.CoinLine.finite_no_ties {v : NNReal} (m L : ℕ) (ε η : ℝ) (hv : v ≠ 0) :
  ∀ᵐ (S : MAIS.CoinLine.Net m) ∂MAIS.CoinLine.Mixed.initial m v,
    ∀ (n : ℕ),
      (∀ (i : Fin L), MAIS.CoinLine.clean (MAIS.CoinLine.run L η S n) (MAIS.CoinLine.train i)) ∧
        MAIS.CoinLine.clean (MAIS.CoinLine.run L η S n) (MAIS.CoinLine.probe L) ∧
          (∀ (i : MAIS.CoinLine.Mixed.Datum L),
              MAIS.CoinLine.clean (MAIS.CoinLine.Mixed.evolve L ε η S n) (MAIS.CoinLine.Mixed.x i)) ∧
            MAIS.CoinLine.clean (MAIS.CoinLine.Mixed.evolve L ε η S n) (MAIS.CoinLine.probe L) := by sorry

theorem MAIS.CoinLine.theorem_one {η : ℝ} (m L : ℕ) (v : NNReal) (hη : 0 < η) :
  ∀ᵐ (S : MAIS.CoinLine.Net m) ∂MAIS.CoinLine.Mixed.initial m v,
    (∃ n, MAIS.CoinLine.recruited L (MAIS.CoinLine.run L η S n)) ∧
        (∀ (n : ℕ), ¬MAIS.CoinLine.dead L (MAIS.CoinLine.run L η S n)) ∧
          Filter.Tendsto (fun n => MAIS.CoinLine.f (MAIS.CoinLine.run L η S n) (MAIS.CoinLine.probe L)) Filter.atTop
            Filter.atTop ∨
      (∃ k,
          MAIS.CoinLine.dead L (MAIS.CoinLine.run L η S k) ∧
            ∀ (n : ℕ), MAIS.CoinLine.run L η S (k + n) = MAIS.CoinLine.run L η S k) ∧
        ∀ (n : ℕ), ¬MAIS.CoinLine.recruited L (MAIS.CoinLine.run L η S n) := by sorry

theorem MAIS.CoinLine.strict_finite_test {v : NNReal} {η : ℝ} (m L : ℕ) (hv : v ≠ 0) (hη : 0 < η) :
  ∀ᵐ (S : MAIS.CoinLine.Net m) ∂MAIS.CoinLine.Mixed.initial m v,
    (∀ (n : ℕ) (j : Fin m) (i : Fin L), MAIS.CoinLine.z (MAIS.CoinLine.run L η S n j).2 i ≠ 0) ∧
      ∀ (b : Bool), S ∈ MAIS.CoinLine.outcome m L η b → ∃ n, MAIS.CoinLine.result L b (MAIS.CoinLine.run L η S n) := by sorry

theorem MAIS.CoinLine.selection_limit {m : ℕ} {η : ℝ} (μ : MeasureTheory.Measure (MAIS.CoinLine.Net m))
  [MeasureTheory.IsProbabilityMeasure μ] (L : ℕ) (hη : 0 < η) :
  Filter.Tendsto (fun n => (μ (MAIS.CoinLine.success m L η n)).toReal) Filter.atTop
    (nhds (μ (⋃ n, MAIS.CoinLine.success m L η n)).toReal) := by sorry

theorem MAIS.CoinLine.proposition_two {L m : ℕ} {η : ℝ} (μ : MeasureTheory.Measure (MAIS.CoinLine.Net m))
  [MeasureTheory.IsProbabilityMeasure μ] (hη : 0 < η) (hlarge : MAIS.CoinLine.Large L η) :
  Filter.Tendsto (fun n => (μ {S | 0 < MAIS.CoinLine.f (MAIS.CoinLine.run L η S n) (MAIS.CoinLine.probe L)}).toReal)
    Filter.atTop
    (nhds
      (μ
          {S |
            MAIS.CoinLine.recruited L S ∨
              MAIS.CoinLine.recruited L (MAIS.CoinLine.step L η S) ∨
                0 < MAIS.CoinLine.f (MAIS.CoinLine.step L η S) (MAIS.CoinLine.probe L)}).toReal) := by sorry

theorem MAIS.CoinLine.Cert.certify_sound {m L : ℕ} {η : ℝ} {S : MAIS.CoinLine.Net m} {B : MAIS.CoinLine.Cert.State m} {b : Bool}
  (hη : 0 < η) {n t : ℕ} {H : MAIS.CoinLine.Cert.Box} (hh : H.Holds η) (h : MAIS.CoinLine.Cert.HoldsNet B S)
  (hc : MAIS.CoinLine.Cert.certify L b n H t B = Bool.true) : S ∈ MAIS.CoinLine.outcome m L η b := by sorry

theorem MAIS.CoinLine.Cert.certify_eventual {η : ℝ} {v : NNReal} (hη : 0 < η) (hv : v ≠ 0) (m L : ℕ) (b : Bool)
  {H : ℕ → MAIS.CoinLine.Cert.Box} (hh : MAIS.CoinLine.Cert.Box.Narrows H η) (hH : ∀ (n : ℕ), (H n).Holds η) :
  ∀ᵐ (S : MAIS.CoinLine.Net m) ∂MAIS.CoinLine.Mixed.initial m v,
    S ∈ MAIS.CoinLine.outcome m L η b →
      ∀ (U : ℕ → MAIS.CoinLine.Cert.State m),
        MAIS.CoinLine.Cert.NarrowsNet U S →
          (∀ᶠ (n : ℕ) in Filter.atTop, MAIS.CoinLine.Cert.HoldsNet (U n) S) →
            ∀ᶠ (n : ℕ) in Filter.atTop, MAIS.CoinLine.Cert.certify L b n (H n) n (U n) = Bool.true := by sorry

theorem MAIS.CoinLine.Cert.compute_spec {v : NNReal} {η : ℝ} {H U : ℕ → MAIS.CoinLine.Cert.Box} {δ : ℚ} (hη : 0 < η)
  (hv : (0 : ℝ) < (v : ℝ)) (hh : MAIS.CoinLine.Cert.Names H η) (hu : MAIS.CoinLine.Cert.Names U √↑v) (m L : ℕ) (hδ : 0 < δ) :
  have a := MAIS.CoinLine.Cert.compute m L H U δ (MAIS.CoinLine.Cert.found hη hv hh hu m L hδ);
  a.r - a.l < δ ∧
    ∃ q,
      a.Holds q ∧
        Filter.Tendsto
          (fun n =>
            ((MAIS.CoinLine.Mixed.initial m v)
                {S | 0 < MAIS.CoinLine.f (MAIS.CoinLine.run L η S n) (MAIS.CoinLine.probe L)}).toReal)
          Filter.atTop (nhds q) := by sorry

theorem MAIS.CoinLine.Cert.computeFast_spec {v : NNReal} {η : ℝ} {H U : ℕ → MAIS.CoinLine.Cert.Box} {δ : ℚ} (hη : 0 < η)
  (hv : (0 : ℝ) < (v : ℝ)) (hh : MAIS.CoinLine.Cert.Names H η) (hu : MAIS.CoinLine.Cert.Names U √↑v) (m L : ℕ) (hδ : 0 < δ) :
  have a := MAIS.CoinLine.Cert.computeFast m L H U δ (MAIS.CoinLine.Cert.fast_found hη hv hh hu m L hδ);
  a.r - a.l < δ ∧
    ∃ q,
      a.Holds q ∧
        Filter.Tendsto
          (fun n =>
            ((MAIS.CoinLine.Mixed.initial m v)
                {S | 0 < MAIS.CoinLine.f (MAIS.CoinLine.run L η S n) (MAIS.CoinLine.probe L)}).toReal)
          Filter.atTop (nhds q) := by sorry

theorem MAIS.CoinLine.Cert.target_zero (m L : ℕ) (η : ℝ) : MAIS.CoinLine.Cert.target m L η 0 = 0 := by sorry

theorem MAIS.CoinLine.Mixed.Tracks.propagates {L m : ℕ} {ε η : ℝ} {S : MAIS.CoinLine.Net m} {j : Fin m}
  {P : MAIS.CoinLine.Mixed.Shape L} (h : MAIS.CoinLine.Mixed.Tracks P (S j)) (hv : MAIS.CoinLine.Mixed.Valid L ε η) :
  MAIS.CoinLine.Mixed.Tracks P (MAIS.CoinLine.Mixed.update L ε η S j) := by sorry

theorem MAIS.CoinLine.Mixed.Tracks.probe_noninc {L m : ℕ} {ε η : ℝ} {S : MAIS.CoinLine.Net m} {j : Fin m}
  {P : MAIS.CoinLine.Mixed.Shape L} (h : MAIS.CoinLine.Mixed.Tracks P (S j)) (hv : MAIS.CoinLine.Mixed.Valid L ε η) :
  MAIS.CoinLine.gate (MAIS.CoinLine.Mixed.update L ε η S j).2 (MAIS.CoinLine.probe L) ≤
    MAIS.CoinLine.gate (S j).2 (MAIS.CoinLine.probe L) := by sorry

theorem MAIS.CoinLine.Mixed.Geometry.pure_persistent {m L : ℕ} {S : MAIS.CoinLine.Net m} {j : Fin m} {ε η : ℝ}
  {p : MAIS.CoinLine.Mixed.Shape L} (h : MAIS.CoinLine.Mixed.Tracks p (S j)) (v : MAIS.CoinLine.Mixed.Valid L ε η)
  {i : MAIS.CoinLine.Mixed.Datum L}
  (hi : ∀ (n : ℕ), 0 < MAIS.CoinLine.Mixed.g (MAIS.CoinLine.Mixed.evolve L ε η S n j).2 i) :
  (Summable fun n => MAIS.CoinLine.Mixed.Geometry.ctrl L ε (MAIS.CoinLine.Mixed.evolve L ε η S n) j) ∧
    (Summable fun n =>
        MAIS.CoinLine.Mixed.norm₂
          ((MAIS.CoinLine.Mixed.evolve L ε η S (n + 1) j).2 - (MAIS.CoinLine.Mixed.evolve L ε η S n j).2)) ∧
      (Antitone fun n => MAIS.CoinLine.Mixed.Geometry.A (-p.y) (MAIS.CoinLine.Mixed.evolve L ε η S n j)) ∧
        ∀ (n : ℕ), p.δ < MAIS.CoinLine.Mixed.Geometry.A (-p.y) (MAIS.CoinLine.Mixed.evolve L ε η S n j) := by sorry

theorem MAIS.CoinLine.Mixed.Geometry.pure_finite {m L : ℕ} {S : MAIS.CoinLine.Net m} {j : Fin m} {ε η : ℝ}
  {p : MAIS.CoinLine.Mixed.Shape L} (h : MAIS.CoinLine.Mixed.Tracks p (S j)) (v : MAIS.CoinLine.Mixed.Valid L ε η)
  (hl :
    ∃ c,
      0 < c ∧
        ∀ (n : ℕ),
          ∀ i ∈ MAIS.CoinLine.Mixed.live L (MAIS.CoinLine.Mixed.evolve L ε η S n j).2,
            c ≤ MAIS.CoinLine.Mixed.residual ε (MAIS.CoinLine.Mixed.evolve L ε η S n) i) :
  ∀ᶠ (n : ℕ) in Filter.atTop, MAIS.CoinLine.Mixed.off L (MAIS.CoinLine.Mixed.evolve L ε η S n j).2 := by sorry

theorem MAIS.CoinLine.Mixed.Basin.finite_freezing {L m : ℕ} {ε η : ℝ} {S : MAIS.CoinLine.Net m}
  (hb : MAIS.CoinLine.Mixed.Basin L S) (hv : MAIS.CoinLine.Mixed.Valid L ε η) :
  ∃ K, ∀ n ≥ K, MAIS.CoinLine.Mixed.evolve L ε η S n = MAIS.CoinLine.Mixed.evolve L ε η S K := by sorry

theorem MAIS.CoinLine.Mixed.gaussian_freezing {L K : ℕ} {ε η : ℝ} (m : ℕ) (v : NNReal) (hv : MAIS.CoinLine.Mixed.Valid L ε η)
  (hK : 0 < K) :
  (MAIS.CoinLine.Mixed.initial m v).real (MAIS.CoinLine.Mixed.late m L ε η K) ≤
    Min.min 1 (4 * ↑m / (Real.pi * η * MAIS.CoinLine.Mixed.minWeight L ε * ↑K)) := by sorry

theorem MAIS.CoinLine.Mixed.probe_error {L K : ℕ} {ε η : ℝ} (m : ℕ) (v : NNReal) (hv : MAIS.CoinLine.Mixed.Valid L ε η)
  (hK : 0 < K) :
  |(MAIS.CoinLine.Mixed.initial m v).real (MAIS.CoinLine.Mixed.selected m L ε η K) -
        (MAIS.CoinLine.Mixed.initial m v).real (MAIS.CoinLine.Mixed.finalSelection m L ε η)| ≤
    Min.min 1 (4 * ↑m / (Real.pi * η * MAIS.CoinLine.Mixed.minWeight L ε * ↑K)) := by sorry

theorem MAIS.CoinLine.Mixed.Geometry.ratio_law {v : NNReal} {F : Set MAIS.CoinLine.Hidden} {I : Set ℝ} (hv : v ≠ 0)
  (hm : MeasurableSet F) (hF : MAIS.CoinLine.Mixed.Geometry.cone F) (hi : MeasurableSet I) :
  (MAIS.CoinLine.Mixed.rowLaw v).real (MAIS.CoinLine.Mixed.Geometry.ratios F I) =
    (MAIS.CoinLine.Mixed.hiddenLaw v).real F * (2 / Real.pi * ∫ (z : ℝ) in I, MAIS.CoinLine.Mixed.Geometry.radial z) := by sorry

theorem MAIS.CoinLine.Mixed.Geometry.classified_width_two {v : NNReal} (hv : v ≠ 0) {ε η : ℝ} (he : 0 < ε) (hu : ε ≤ 1)
  (hp : 0 < η) (hs : η ≤ 1 / (512 * 9 ^ 3)) :
  194796 / 1000000 ≤
    (MAIS.CoinLine.Mixed.initial 2 v).real
      {S |
        S ∈ MAIS.CoinLine.Mixed.Geometry.strictEvent 2 ∧
          ((∀ᶠ (n : ℕ) in Filter.atTop,
              0 < MAIS.CoinLine.f (MAIS.CoinLine.Mixed.evolve 4 ε η S n) (MAIS.CoinLine.probe 4)) ∨
            ∀ᶠ (n : ℕ) in Filter.atTop,
              MAIS.CoinLine.f (MAIS.CoinLine.Mixed.evolve 4 ε η S n) (MAIS.CoinLine.probe 4) ≤ 0)} := by sorry

theorem MAIS.CoinLine.Mixed.Ray.four_exact {q : ℚ} :
  q ∈ MAIS.CoinLine.Mixed.Ray.exceptional 4 ↔ q = 4 / 11 ∨ q = 16 / 25 ∨ q = 48 / 67 ∨ q = 24 / 29 ∨ q = 13 / 14 := by sorry

theorem MAIS.CoinLine.Mixed.Geometry.generic_single_live {m L : ℕ} {S : MAIS.CoinLine.Net m} {ε η : ℝ}
  (hl : MAIS.CoinLine.Mixed.Ray.supported L) (hg : ∀ q ∈ MAIS.CoinLine.Mixed.Ray.exceptional L, ε ≠ ↑q) (he : 0 < ε)
  (hu : ε ≤ 1) (hp : 0 < η) (hs : η ≤ 1 / (512 * MAIS.CoinLine.Mixed.B L ^ 3))
  (ho : MAIS.CoinLine.Mixed.Geometry.EventuallyOne L (MAIS.CoinLine.Mixed.evolve L ε η S))
  (ha : MAIS.CoinLine.Mixed.Geometry.PersistentSign L (MAIS.CoinLine.Mixed.evolve L ε η S)) :
  (∀ᶠ (n : ℕ) in Filter.atTop, 0 < MAIS.CoinLine.f (MAIS.CoinLine.Mixed.evolve L ε η S n) (MAIS.CoinLine.probe L)) ∨
    ∀ᶠ (n : ℕ) in Filter.atTop, MAIS.CoinLine.f (MAIS.CoinLine.Mixed.evolve L ε η S n) (MAIS.CoinLine.probe L) ≤ 0 := by sorry

theorem MAIS.CoinLine.Mixed.Geometry.gaussian_single_live {L : ℕ} {ε η : ℝ} (m : ℕ) (v : NNReal)
  (hl : MAIS.CoinLine.Mixed.Ray.supported L) (hg : ∀ q ∈ MAIS.CoinLine.Mixed.Ray.exceptional L, ε ≠ ↑q) (he : 0 < ε)
  (hu : ε ≤ 1) (hp : 0 < η) (hs : η ≤ 1 / (512 * MAIS.CoinLine.Mixed.B L ^ 3)) :
  ∀ᵐ (S : MAIS.CoinLine.Net m) ∂MAIS.CoinLine.Mixed.initial m v,
    MAIS.CoinLine.Mixed.Geometry.EventuallyOne L (MAIS.CoinLine.Mixed.evolve L ε η S) →
      MAIS.CoinLine.Mixed.Geometry.PersistentSign L (MAIS.CoinLine.Mixed.evolve L ε η S) →
        MAIS.CoinLine.Mixed.Geometry.Decides L (MAIS.CoinLine.Mixed.evolve L ε η S) := by sorry

end
