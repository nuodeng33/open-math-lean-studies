module
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RepresentationTheory.Character
public import Mathlib.Tactic
@[expose] public section
set_option maxHeartbeats 4000000
theorem groupPalomarFinFive : NeZero (4 + 1 : ℕ) := inferInstance
theorem groupPalomarNat2 : (2 : ℕ).AtLeastTwo := inferInstance
theorem groupPalomarNat3 : (3 : ℕ).AtLeastTwo := inferInstance
theorem groupPalomarNat5 : (5 : ℕ).AtLeastTwo := inferInstance
theorem groupPalomarNat10 : (10 : ℕ).AtLeastTwo := inferInstance
theorem groupPalomarNat21 : (21 : ℕ).AtLeastTwo := inferInstance
theorem groupPalomarNat24 : (24 : ℕ).AtLeastTwo := inferInstance
theorem groupPalomarNat36 : (36 : ℕ).AtLeastTwo := inferInstance
theorem groupPalomarNat49 : (49 : ℕ).AtLeastTwo := inferInstance
theorem groupPalomarNat81 : (81 : ℕ).AtLeastTwo := inferInstance
theorem groupPalomarNat99 : (99 : ℕ).AtLeastTwo := inferInstance
theorem groupPalomarNat120 : (120 : ℕ).AtLeastTwo := inferInstance
theorem groupPalomarNat568 : (568 : ℕ).AtLeastTwo := inferInstance
namespace MAIS.Decay end MAIS.Decay section
open scoped Pointwise namespace MAIS.Decay
section HalfSets
variable {G : Type*} [Group G]
variable [Finite G]
end HalfSets
open scoped BigOperators
section Correlation
variable {G : Type*} [Group G] [Fintype G]
noncomputable section
def mean (f : G → ℝ) : ℝ := (∑ x, f x) / Fintype.card G
def center (f : G → ℝ) (x : G) : ℝ := f x - mean f
def sqNorm (f : G → ℝ) : ℝ := ∑ x, (f x) ^ 2
def parameterSqNorm (u v w : G → ℝ) : ℝ := sqNorm u + sqNorm v + sqNorm w
def correlation (u v w : G → ℝ) : ℝ :=
  (∑ a, ∑ b, center w (a * b) * max 0 (u a + v b)) / (Fintype.card G : ℝ) ^ 2
def universalBound (G : Type*) [Fintype G] : ℝ := 1 / (4 * Real.sqrt 2 * Fintype.card G)
variable {ι : Type*} [Fintype ι]
def networkCorrelation (u v w : ι → G → ℝ) : ℝ := ∑ i, correlation (u i) (v i) (w i)
def networkSqNorm (u v w : ι → G → ℝ) : ℝ := ∑ i, parameterSqNorm (u i) (v i) (w i)
/-- Summed ReLU logits for the group multiplication task. -/
def networkLogits (u v w : ι → G → ℝ) (a b c : G) : ℝ :=
  ∑ i, w i c * max 0 (u i a + v i b)
end end Correlation end MAIS.Decay end section
open scoped BigOperators Topology
open Filter namespace MAIS.Decay
variable {G : Type*} [Group G] [Fintype G]
variable {ι : Type*} [Fintype ι]
noncomputable section
/-- One example's cross-entropy for logits indexed by group elements. -/
def crossEntropy (z : G → ℝ) (label : G) : ℝ :=
  Real.log (∑ c, Real.exp (z c)) - z label
/-- Arithmetic mean over the full group input table. -/
def tableMean (f : G → G → ℝ) : ℝ :=
  (∑ a, ∑ b, f a b) / (Fintype.card G : ℝ) ^ 2
/-- Cross-entropy on the group multiplication task with the uniform full table. -/
def networkCrossEntropy (u v w : ι → G → ℝ) : ℝ :=
  tableMean fun a b => crossEntropy (networkLogits u v w a b) (a * b)
/-- The full A5 objective with ordinary squared Euclidean weight decay. -/
def decayObjective (rate : ℝ) (u v w : ι → G → ℝ) : ℝ :=
  networkCrossEntropy u v w + rate * networkSqNorm u v w
/-- The exact decay threshold is the greatest attainable single-neuron ratio. -/
def decayThreshold (G : Type*) [Group G] [Fintype G] : ℝ :=
  sSup {r : ℝ | ∃ u v w : G → ℝ,
    0 < parameterSqNorm u v w ∧ r = correlation u v w / parameterSqNorm u v w}
end end MAIS.Decay end section namespace MAIS.Decay noncomputable section
variable {G : Type*} [Group G] [Fintype G]
/-- Equation (2) in the paper; the sign character is not fixed in advance. -/
def SignNeuron (u v w : G → ℝ) : Prop :=
  letI : (2 : ℕ).AtLeastTwo := groupPalomarNat2
  ∃ (h ε η : ℝ) (χ : G → ℝ), 0 < h ∧ (ε = 1 ∨ ε = -1) ∧ (η = 1 ∨ η = -1) ∧
    (∀ a, χ a = 1 ∨ χ a = -1) ∧ (∀ a b, χ (a*b) = χ a * χ b) ∧ (∃ a, χ a = -1) ∧
    (∀ a, u a = h * ε * χ a) ∧ (∀ a, v a = h * η * χ a) ∧
    (∀ a, w a = Real.sqrt 2 * h * ε * η * χ a)
open Filter Topology
end end MAIS.Decay end section namespace MAIS.Decay noncomputable section
variable {G : Type*} [Group G] [Fintype G]
/-- The fiber ab = c is parametrized bijectively by a ↦ (a,a⁻¹c). -/
def fiberProfile (u v : G → ℝ) (c : G) :=
  (∑ a, max 0 (u a + v (a⁻¹*c))) / (Fintype.card G : ℝ)^2
end end MAIS.Decay end section namespace MAIS.Decay noncomputable section
/-- Proposition 3 for every odd p ≥ 3, with C_p realized by addition mod p. -/
theorem odd_cyclic_threshold (p : ℕ) [NeZero p] (hp : 3 ≤ p) (ho : Odd p) :
    Real.sqrt (((p:ℝ)^2-1)*((p:ℝ)^2+3)) / (4*Real.sqrt 6*(p:ℝ)^3) ≤
      decayThreshold (Multiplicative (Fin p)) ∧
    decayThreshold (Multiplicative (Fin p)) < 1/(4*Real.sqrt 2*p) := by sorry
/-- Explicit order constants, uniform down to p=3. -/
theorem odd_cyclic_order (p : ℕ) [NeZero p] (hp : 3 ≤ p) (ho : Odd p) :
    (1 / (4 * Real.sqrt 6)) / p ≤ decayThreshold (Multiplicative (Fin p)) ∧
    decayThreshold (Multiplicative (Fin p)) < (1 / (4 * Real.sqrt 2)) / p := by sorry
end end MAIS.Decay end section namespace MAIS.Decay noncomputable section
open Filter Topology
/-- Closed convex hull of all limits of ordinary differentials at x.
The closure in the product retains the dependence of the base point on the
differential; this is not an independently chosen activation mask. -/
def clarkeHull {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : W → ℝ) (x : W) : Set (W →L[ℝ] ℝ) :=
  closure (convexHull ℝ {p | (x, p) ∈
    closure {z : W × (W →L[ℝ] ℝ) | HasFDerivAt f z.2 z.1}})
abbrev Weights (ι G : Type*) := (ι → G → ℝ) × (ι → G → ℝ) × (ι → G → ℝ)
variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι]
def energy (rate : ℝ) (x : Weights ι G) := decayObjective rate x.1 x.2.1 x.2.2
end end MAIS.Decay end section namespace MAIS.Decay noncomputable section
open Filter Topology MeasureTheory Set
/-- Coordinatewise integral formulation of a locally absolutely continuous
curve on [0,∞), with locally integrable velocity v. -/
structure IntegralCurve (x v : ℝ → ℝ) : Prop where
  cont : ContinuousOn x (Ici 0)
  int : ∀ b, 0 ≤ b → IntegrableOn v (Icc 0 b)
  inc : ∀ a b, 0 ≤ a → a ≤ b → x b - x a = ∫ t in Ioc a b, v t
variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι]
/-- Euclidean pairing in the paper's actual coordinates with counting measure,
not the maximum norm on Lean's product/Pi types. -/
def parameterPair (x y : Weights ι G) :=
  ∑ i, ((∑ a, x.1 i a * y.1 i a) + (∑ a, x.2.1 i a * y.2.1 i a)
    + (∑ a, x.2.2 i a * y.2.2 i a))
def sizeSq (x : Weights ι G) := networkSqNorm x.1 x.2.1 x.2.2
/-- Complete integral solution: the three blocks are locally absolutely
continuous with the displayed velocity; a.e. its negative is the counting-ℓ²
Riesz representative of an element of the actual Clarke hull. -/
structure IsClarkeFlow (rate : ℝ) (x v : ℝ → Weights ι G) : Prop where
  u : ∀ i a, IntegralCurve (fun t => (x t).1 i a) (fun t => (v t).1 i a)
  w : ∀ i a, IntegralCurve (fun t => (x t).2.1 i a) (fun t => (v t).2.1 i a)
  z : ∀ i a, IntegralCurve (fun t => (x t).2.2 i a) (fun t => (v t).2.2 i a)
  inclusion : ∀ᵐ t ∂volume.restrict (Ici 0), ∃ p ∈ clarkeHull (energy rate) (x t),
    ∀ y, p y = -parameterPair (v t) y
variable {rate : ℝ} {x v : ℝ → Weights ι G}
end end MAIS.Decay end section namespace MAIS.Decay noncomputable section
open Filter Topology
variable {G ι : Type*} [Group G] [Fintype G] [Nontrivial G] [Fintype ι] [Nonempty ι]
def HasSignCharacter (G : Type*) [Group G] : Prop :=
  ∃ χ : G → ℝ, (∀ a, χ a = 1 ∨ χ a = -1) ∧ (∀ a b, χ (a*b) = χ a * χ b) ∧
    (∃ a, χ a = -1)
/-- Theorem 1. The max in (1) is written with value twice Λ; both unit
sphere maxima and the exact objective and flow conclusions are included. -/
theorem group_decay_threshold (G ι : Type*) [Group G] [Fintype G] [Nontrivial G]
    [Fintype ι] [Nonempty ι] (rate : ℝ) (hr : 0 < rate) :
    0 < decayThreshold G ∧
    IsGreatest {r : ℝ | ∃ u v w : G → ℝ,
      parameterSqNorm u v w = 1 ∧ r = correlation u v w} (decayThreshold G) ∧
    IsGreatest {r : ℝ | ∃ u v w : ι → G → ℝ,
      networkSqNorm u v w = 1 ∧ r = networkCorrelation u v w} (decayThreshold G) ∧
    IsGreatest {r : ℝ | ∃ u v : G → ℝ, 0 < sqNorm u + sqNorm v ∧
      r = Real.sqrt (sqNorm (center (fiberProfile u v))) / Real.sqrt (sqNorm u + sqNorm v)}
      (2 * decayThreshold G) ∧
    decayThreshold G ≤ universalBound G ∧
    (decayThreshold G ≤ rate →
      (∀ y : Weights ι G, y ≠ 0 → energy rate (0 : Weights ι G) < energy rate y) ∧
      (∀ x v : ℝ → Weights ι G, IsClarkeFlow rate x v → Tendsto x atTop (𝓝 0))) ∧
    (decayThreshold G < rate →
      ∀ x v : ℝ → Weights ι G, IsClarkeFlow rate x v → ∀ t, 0 ≤ t →
      Real.sqrt (sizeSq (x t)) ≤ Real.sqrt (sizeSq (x 0)) *
        Real.exp (-2 * (rate - decayThreshold G) * t)) ∧
    (rate < decayThreshold G →
      ¬ IsLocalMin (energy (ι := ι) (G := G) rate) 0 ∧
      ∃ y : Weights ι G, y ≠ 0 ∧ ∀ z : Weights ι G, energy rate y ≤ energy rate z) ∧
    (decayThreshold G = universalBound G ↔ HasSignCharacter G) ∧
    (decayThreshold G = universalBound G ↔ ∃ H : Subgroup G, H.index = 2) ∧
    (∀ u v w : ι → G → ℝ, networkCorrelation u v w = universalBound G * networkSqNorm u v w ↔
      ∀ i, (u i = 0 ∧ v i = 0 ∧ w i = 0) ∨ SignNeuron (u i) (v i) (w i)) := by sorry
end end MAIS.Decay end section namespace MAIS.Decay noncomputable section
open Filter Topology Set
variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
structure IsSign (χ : G → ℝ) : Prop where
  sign : ∀ a, χ a = 1 ∨ χ a = -1
  mul : ∀ a b, χ (a*b) = χ a * χ b
  neg : ∃ a, χ a = -1
variable {χ : G → ℝ}
end end MAIS.Decay end section namespace MAIS.Decay noncomputable section
open Filter Topology Set MeasureTheory
variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
variable {χ : G → ℝ}
/-- Theorem 2: all trajectories obey the upper rate. If a nontrivial sign
character exists, at every positive width one attains the stated equivalent,
including the exact constant, not merely a matching big-Theta exponent. -/
theorem group_decay_critical_rate (G ι : Type*) [Group G] [Fintype G] [Nontrivial G]
    [Fintype ι] [Nonempty ι] :
    (∀ x v : ℝ → Weights ι G, IsClarkeFlow (decayThreshold G) x v →
      ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → Real.sqrt (sizeSq (x t)) ≤ C / Real.sqrt (1+t)) ∧
    (HasSignCharacter G → ∃ x v : ℝ → Weights ι G,
      IsClarkeFlow (decayThreshold G) x v ∧
      Tendsto (fun t => Real.sqrt (sizeSq (x t)) /
        (Fintype.card G * Real.sqrt (2/t))) atTop (𝓝 1)) := by sorry
end end MAIS.Decay end section namespace MAIS.Decay noncomputable section
open Filter Topology Set MeasureTheory
variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι]
variable {r : ℝ} {x v : ℝ → Weights ι G}
def predictor (z : Weights ι G) (a b c : G) : ℝ :=
  Real.exp (networkLogits z.1 z.2.1 z.2.2 a b c) /
    ∑ d, Real.exp (networkLogits z.1 z.2.1 z.2.2 a b d)
/-- Output-centered logit table. -/
def centered (z : Weights ι G) (a b c : G) := center (networkLogits z.1 z.2.1 z.2.2 a b) c
/-- Probability-normalized tensor L² norm. -/
def tensorNorm (z : Weights ι G) :=
  Real.sqrt (tableMean fun a b => mean fun c => centered z a b c ^ 2)
/-- Correlation with the pullback of any complex character. Division by zero
returns zero in Lean, also matching the specified convention at the zero tensor. -/
def characterBeta (z : Weights ι G) (χ : G → ℂ) : ℂ :=
  (∑ a, ∑ b, ∑ c, (centered z a b c : ℂ) * star (χ (a*b*c⁻¹))) /
    ((Fintype.card G : ℂ)^3 * (tensorNorm z : ℂ))
/-- Input classes are finite sets of characters, e.g., {χ,conj χ}. The
theorem below holds for *every* choice of classes, so does not require
orthogonality, classification or any representation assumptions. -/
def keySet (classes : Set (Finset (G → ℂ))) (ε : ℝ) (z : Weights ι G) :=
  {C ∈ classes | ε ≤ Real.sqrt (∑ χ ∈ C, ‖characterBeta z χ‖ ^ 2)}
end end MAIS.Decay end section namespace MAIS.Decay noncomputable section
open CategoryTheory Set
variable {G : Type} [Group G]
def irreducibles (G : Type) [Group G] : Set (G → ℂ) :=
  {φ | ∃ V : FDRep ℂ G, Simple V ∧ V.character = φ}
open scoped Classical in
def conjugateClass (φ : G → ℂ) : Finset (G → ℂ) := {φ,star φ}
def characterClasses (G : Type) [Group G] : Set (Finset (G → ℂ)) :=
  conjugateClass '' {φ ∈ irreducibles G | φ ≠ 1}
variable {χ : G → ℝ}
def signC (χ : G → ℝ) : G → ℂ := fun a => χ a
variable [Fintype G]
end end MAIS.Decay end section namespace MAIS.Decay noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
def iidGaussian (ι G : Type*) [Fintype ι] [Fintype G] (τ : ℝ) : Measure (Weights ι G) :=
  let P := Measure.pi fun _ : ι => Measure.pi fun _ : G => gaussianReal 0 ⟨τ^2,sq_nonneg _⟩
  P.prod (P.prod P)
/-- The open sets are uniform over all decay rates at or above threshold.
No group character list, sign vector, chamber permanence or support estimate
is an extra hypothesis. The conclusion quantifies over all complete flows. -/
theorem group_decay_selection (G : Type) [Group G] [Fintype G] [Nontrivial G]
    (ι : Type*) [Fintype ι] [Nonempty ι]
    (h : ∃! H : Subgroup G, H.index = 2)
    {ε : ℝ} (hε : 0 < ε) (he : ε < Real.sqrt 2 * decayThreshold G) :
    ∃ (χ : G → ℝ) (U V : Set (Weights ι G)),
      IsSign χ ∧ (∀ φ, IsSign φ → φ = χ) ∧ {signC χ} ∈ characterClasses G ∧
      IsOpen U ∧ U.Nonempty ∧ IsOpen V ∧ V.Nonempty ∧ Disjoint U V ∧
      (∀ μ : Measure (Weights ι G), μ.IsOpenPosMeasure → 0 < μ U ∧ 0 < μ V) ∧
      (∀ τ : ℝ, 0 < τ → 0 < iidGaussian ι G τ U ∧ 0 < iidGaussian ι G τ V) ∧
      (∀ z ∈ U, keySet (characterClasses G) ε z = {{signC χ}}) ∧
      (∀ z ∈ V, keySet (characterClasses G) ε z = ∅) ∧
      ∀ r ≥ decayThreshold G, ∀ x v, IsClarkeFlow r x v →
        (x 0 ∈ U → ∀ t : ℝ, 0 ≤ t → keySet (characterClasses G) ε (x t) = {{signC χ}}) ∧
        (x 0 ∈ V → ∀ t : ℝ, 0 ≤ t → keySet (characterClasses G) ε (x t) = ∅) ∧
        ∀ a b c, Tendsto (fun t => predictor (x t) a b c) atTop (𝓝 (Fintype.card G : ℝ)⁻¹) := by sorry
end end MAIS.Decay end section
open scoped BigOperators namespace MAIS.CosetSelection
abbrev S5 := Equiv.Perm (Fin 5)
noncomputable section
abbrev PointTiles (I : Type*) := I × (Fin 5 × Fin 5)
instance finiteIntegerUnitsPalomar : Fintype ℤˣ where
  elems := {1, -1}
  complete x := by obtain rfl | rfl := Int.units_eq_one_or x <;> simp
abbrev ParityTiles := ℤˣ × ℤˣ
def firstFourEmbedding : Fin 4 ↪ Fin 5 :=
  ⟨fun i => i.castLE (by decide), fun _ _ h => Fin.ext (congrArg (fun j : Fin 5 => j.val) h)⟩
abbrev FiveCells := PointTiles (Fin 5)
abbrev FourParityCells := PointTiles (Fin 4) ⊕ ParityTiles
section Replication
variable {G J : Type*} [Fintype J] [DecidableEq J]
end Replication end noncomputable section end end MAIS.CosetSelection end section namespace MAIS.Decay noncomputable section
open Set Filter Topology MeasureTheory
variable {G : Type} {ι : Type*} [Group G] [Fintype G] [Fintype ι]
variable {r k R ε : ℝ} {y : Weights ι G}
variable {K : Set (Finset (G → ℂ))}
/-- Every preactivation positive at the specified balanced split stays
positive (in particular, on each designated rectangle). -/
def keepsLive (y z : Weights ι G) : Prop :=
  ∀ i a b, 0 < y.1 i a + y.2.1 i b → 0 < z.1 i a + z.2.1 i b
def allCorrect (y : Weights ι G) : Prop :=
  ∀ a b c, c ≠ a*b → centered y a b c < centered y a b (a*b)
/-- Conditions needed beyond the dynamical estimate. -/
def basinEvent (ε : ℝ) (K : Set (Finset (G → ℂ))) (correct : Prop)
    (z : Weights ι G) : Prop :=
  keySet (characterClasses G) ε z = K ∧ (correct → allCorrect z)
end end MAIS.Decay end section namespace MAIS.CosetSelection
open MAIS.Decay
abbrev TwoSet := {p : Finset (Fin 5) // p.card = 2}
instance actPairs : MulAction S5 TwoSet where
  smul s p := ⟨p.val.map s.toEmbedding, by rw [Finset.card_map,p.property]⟩
  one_smul p := by
    apply Subtype.ext
    change p.val.map (1 : S5).toEmbedding = p.val
    ext i
    simp
    change i ∈ p.val ↔ i ∈ p.val
    rfl
  mul_smul a b p := by
    apply Subtype.ext
    change p.val.map (a*b).toEmbedding = (p.val.map b.toEmbedding).map a.toEmbedding
    rw [Finset.map_map]
    rfl
section
variable (X : Type) [MulAction S5 X] [Fintype X] [DecidableEq X]
noncomputable def onFunctions : Representation ℂ S5 (X → ℂ) where
  toFun s := {
    toFun := fun f x => f (s⁻¹ • x)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  map_one' := by ext f x; simp
  map_mul' := by intro s r; ext f x; simp [mul_smul]
noncomputable def permFD := FDRep.of (onFunctions X)
end end MAIS.CosetSelection end section namespace MAIS.CosetSelection
open MAIS.Decay CategoryTheory
noncomputable section
def pointChar := (permFD (Fin 5)).character
def standard : S5 → ℂ := pointChar - 1
end end MAIS.CosetSelection end section namespace MAIS.CosetSelection
open MAIS.Decay
noncomputable section
open scoped Classical
def sgn (a : S5) : ℝ := ((Equiv.Perm.sign a : ℤ) : ℝ)
def signs := signC sgn
def parts (S : Set (S5 → ℂ)) : Set (Finset (S5 → ℂ)) :=
  (fun c => {c}) '' S
end end MAIS.CosetSelection end section namespace MAIS.CosetSelection
open MAIS.Decay
noncomputable section
def pair01 : TwoSet := ⟨{0,1},by decide⟩
open scoped Classical
end end MAIS.CosetSelection end section namespace MAIS.CosetSelection
open MAIS.Decay
noncomputable section
open scoped Classical
structure Cell where
  A : S5 → Prop
  B : S5 → Prop
  D : S5 → Prop
  q : ℝ
  k : ℝ
namespace Cell
variable (j : Cell)
def L :=
  letI : (2 : ℕ).AtLeastTwo := groupPalomarNat2
  Real.sqrt (2 / (j.q * (1 - j.q)))
def h :=
  letI : (2 : ℕ).AtLeastTwo := groupPalomarNat2
  Real.sqrt (j.k / (2 * j.L))
def u (a : S5) := if j.A a then j.h else -j.h
def v (b : S5) := if j.B b then j.h else -j.h
def dir (c : S5) := (if j.D c then (1:ℝ) else 0) - j.q
def w (c : S5) := j.h * j.L * j.dir c
def slice (n : ℕ) := { j with k := j.k / (n+1) }
end Cell
variable {J : Type} [Fintype J]
def network (C : J → Cell) : Weights J S5 :=
  (fun j => (C j).u,fun j => (C j).v,fun j => (C j).w)
def split (C : J → Cell) (i : J) (n : ℕ) : J ⊕ Fin n → Cell :=
  Sum.elim (fun j => if j = i then (C j).slice n else C j) (fun _ => (C i).slice n)
end end MAIS.CosetSelection end section namespace MAIS.CosetSelection
open MAIS.Decay
noncomputable section
open scoped Classical
variable {X : Type} [Fintype X]
def grid (f g : S5 → X) (o : S5 → X → X) (k q : ℝ) (i : X × X) : Cell :=
  ⟨fun a => f a = i.1,fun b => g b = i.2,fun c => o c i.2 = i.1,q,k⟩
def acted [MulAction S5 X] (x : X) (k q : ℝ) : X × X → Cell :=
  grid (fun a => a • x) (fun b => b⁻¹ • x) (fun s y => s • y) k q
def parityGrid (b : ℝ) : ParityTiles → Cell :=
  letI : (2 : ℕ).AtLeastTwo := groupPalomarNat2
  grid Equiv.Perm.sign (fun a => (Equiv.Perm.sign a)⁻¹)
    (fun a y => Equiv.Perm.sign a * y) b (1/2)
variable {I : Type} [Fintype I]
def pointGrid (m : I ↪ Fin 5) (t : ℝ) (j : PointTiles I) := acted (m j.1) t (1/5) j.2
variable {J : Type} [Fintype J]
end end MAIS.CosetSelection end section namespace MAIS.CosetSelection
open MAIS.Decay
noncomputable section
open scoped Classical
abbrev Row1 := FiveCells ⊕ Fin 3
abbrev Row2 := FourParityCells ⊕ Fin 24
abbrev Row3 := ((Fin 5 × Fin 5) ⊕ ParityTiles) ⊕ Fin 99
abbrev Row4 := ((TwoSet × TwoSet) ⊕ ParityTiles) ⊕ Fin 24
def cellsOne (t : ℝ) : Row1 → Cell :=
  letI : NeZero (4 + 1 : ℕ) := groupPalomarFinFive
  letI : (3 : ℕ).AtLeastTwo := groupPalomarNat3
  split (pointGrid (Function.Embedding.refl (Fin 5)) t) (0,0,0) 3
def cellsTwo : Row2 → Cell :=
  letI : NeZero (4 + 1 : ℕ) := groupPalomarFinFive
  letI : (2 : ℕ).AtLeastTwo := groupPalomarNat2
  letI : (24 : ℕ).AtLeastTwo := groupPalomarNat24
  letI : (568 : ℕ).AtLeastTwo := groupPalomarNat568
  letI : (81 : ℕ).AtLeastTwo := groupPalomarNat81
  split (Sum.elim (pointGrid firstFourEmbedding (Real.log 2))
    (parityGrid (Real.log (568/81)))) (.inl (0,0,0)) 24
def cellsThree : Row3 → Cell :=
  letI : NeZero (4 + 1 : ℕ) := groupPalomarFinFive
  letI : (36 : ℕ).AtLeastTwo := groupPalomarNat36
  letI : (5 : ℕ).AtLeastTwo := groupPalomarNat5
  letI : (49 : ℕ).AtLeastTwo := groupPalomarNat49
  letI : (99 : ℕ).AtLeastTwo := groupPalomarNat99
  split (Sum.elim (acted (0:Fin 5) (Real.log 36) (1/5)) (parityGrid (Real.log 49)))
    (.inl (0,0)) 99
def cellsFour : Row4 → Cell :=
  letI : (21 : ℕ).AtLeastTwo := groupPalomarNat21
  letI : (10 : ℕ).AtLeastTwo := groupPalomarNat10
  letI : (49 : ℕ).AtLeastTwo := groupPalomarNat49
  letI : (24 : ℕ).AtLeastTwo := groupPalomarNat24
  split (Sum.elim (acted pair01 (Real.log 21) (1/10)) (parityGrid (Real.log 49)))
    (.inl (pair01,pair01)) 24
end end MAIS.CosetSelection end section namespace MAIS.CosetSelection noncomputable section
open MAIS.Decay
open scoped Classical
def κ₁ : ℝ := 5265 / 84938
end end MAIS.CosetSelection end section namespace MAIS.CosetSelection noncomputable section
open MAIS.Decay
open scoped Classical
variable {f : S5 → ℝ} {r u : ℝ}
def rowRate (κ : ℝ) :=
  letI : (120 : ℕ).AtLeastTwo := groupPalomarNat120
  letI : (2 : ℕ).AtLeastTwo := groupPalomarNat2
  κ/(120*Real.sqrt 2)
def κ₂ : ℝ := 1/100
end end MAIS.CosetSelection end section namespace MAIS.CosetSelection noncomputable section
open MAIS.Decay Set Filter Topology MeasureTheory
variable {J : Type} [Fintype J] {C : J → Cell} {f : S5 → ℝ} {S : Set (S5 → ℂ)}
variable {z y : Weights J S5} {r : ℝ}
def score (z : Weights J S5) := networkLogits z.1 z.2.1 z.2.2
def accurate (m : ℝ) (z : Weights J S5) : Prop :=
  allCorrect z ∧ ∀ a b c : S5, c ≠ a*b → m ≤ score z a b (a*b) - score z a b c
def tied (n : ℕ) (p : ℝ) (z : Weights J S5) : Prop :=
  ∀ a b : S5, (∀ c, score z a b c ≤ score z a b (a*b)) ∧
    (∑ c, if score z a b c = score z a b (a*b) then 1 else 0 : ℕ) = n ∧
    predictor z a b (a*b) = p
/-- The open basin and its conclusions. The designated rectangles are
nonempty for every index, and remain active up to and including the limit.
The event holds at all nonnegative times, hence in particular eventually.
The lower bound uses Gaussian outer measure, so includes every measurable
selection and requires no uniform exception set or uniqueness. -/
def SelectionRow (ε r : ℝ) (C : J → Cell) (S : Set (S5 → ℂ))
    (correct : Prop) (P : Weights J S5 → Prop) : Prop :=
  Fintype.card J = 128 ∧
  (∀ j, (∃ a b, (C j).A a ∧ (C j).B b) ∧
    ∀ a b, (C j).A a → (C j).B b → 0 < (network C).1 j a + (network C).2.1 j b) ∧
  ∃ U : Set (Weights J S5), IsOpen U ∧ network C ∈ U ∧
    (∀ x v, IsClarkeFlow r x v → x 0 ∈ U →
      (∀ t ≥ 0, keepsLive (network C) (x t) ∧ basinEvent ε (parts S) correct (x t)) ∧
      ∃ z, Tendsto x atTop (𝓝 z) ∧ IsLocalMin (energy r) z ∧
        keepsLive (network C) z ∧ predictor z = predictor (network C) ∧ P z) ∧
    ∀ τ : ℝ, 0 < τ → ∀ X : Weights J S5 → ℝ → Weights J S5,
      (∀ z, X z 0 = z) → (∀ z, ∃ v, IsClarkeFlow r (X z) v) →
      0 < liminf (fun t => iidGaussian J S5 τ {z | basinEvent ε (parts S) correct (X z t)}) atTop
end end MAIS.CosetSelection end section namespace MAIS.CosetSelection noncomputable section
open MAIS.Decay
abbrev Tab := TwoSet → ℂ
section
local instance finFivePalomarInstance : NeZero (4 + 1 : ℕ) := groupPalomarFinFive
theorem bdCardPalomar : ({1,3} : Finset (Fin 5)).card = 2 := by decide
def bd : TwoSet := ⟨{1,3},bdCardPalomar⟩
theorem adCardPalomar : ({0,3} : Finset (Fin 5)).card = 2 := by decide
def ad : TwoSet := ⟨{0,3},adCardPalomar⟩
theorem bcCardPalomar : ({1,2} : Finset (Fin 5)).card = 2 := by decide
def bc : TwoSet := ⟨{1,2},bcCardPalomar⟩
theorem acCardPalomar : ({0,2} : Finset (Fin 5)).card = 2 := by decide
def ac : TwoSet := ⟨{0,2},acCardPalomar⟩
end
def tab (p : TwoSet) : Tab := Pi.single p 1
/-- Alternating both two-box columns (0,1),(2,3); singleton column 4. -/
def alternating32 : Tab := tab bd - tab ad - tab bc + tab ac
end end MAIS.CosetSelection end section namespace MAIS.CosetSelection noncomputable section
open MAIS.Decay CategoryTheory LinearMap
/-- A tableau of shape (3,2) is a relabelling of the seed with columns
(0,1), (2,3), (4). Hence its polytabloids are this full S5 orbit. -/
def specht32 := Submodule.span ℂ (Set.range fun a : S5 => onFunctions TwoSet a alternating32)
theorem specht_stable (a : S5) (w : Tab) (hw : w ∈ specht32) :
    onFunctions TwoSet a w ∈ specht32 := by
  suffices specht32 ≤ specht32.comap (onFunctions TwoSet a) from this hw
  apply Submodule.span_le.mpr
  rintro _ ⟨b,rfl⟩
  apply Submodule.subset_span
  exact ⟨a*b,by dsimp only; rw [map_mul]; rfl⟩
def spechtAction : Representation ℂ S5 specht32 where
  toFun a := (onFunctions TwoSet a).restrict (specht_stable a)
  map_one' := by ext; simp
  map_mul' := by intro a b; ext; simp
/-- Theorem 5 including the Specht-module name. -/
theorem group_decay_selection_s5 {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1/20) :
    (0 < κ₁ ∧ κ₁ < 1/4) ∧ (0 < κ₂ ∧ κ₂ < 1/4) ∧
    (∃ t : ℝ, Real.log (9/5) < t ∧ t < Real.log 2 ∧
      SelectionRow ε (rowRate κ₁) (cellsOne t) {standard} True (accurate (2*t))) ∧
    SelectionRow ε (rowRate κ₁) cellsTwo {standard,signs} True (accurate (Real.log 2)) ∧
    SelectionRow ε (rowRate κ₂) cellsThree {standard,signs} False (tied 12 (147/2000)) ∧
    SelectionRow ε (rowRate κ₂) cellsFour {standard,signs,(FDRep.of spechtAction).character} False (tied 6 (343/3000)) := by sorry
end end MAIS.CosetSelection end
