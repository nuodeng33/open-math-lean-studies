module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.HausdorffDistance
@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ProbabilityTheory
open scoped RealInnerProductSpace NNReal
namespace Dictionary
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
abbrev Dir (E : Type*) [NormedAddCommGroup E] := ↥(Metric.sphere (0:E) 1)
abbrev Dict (E : Type*) [NormedAddCommGroup E] (m : ℕ) := Fin m → Dir E
abbrev Code (m : ℕ) := Fin m → ℝ
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}
def fit (U : Dict E m) (z : Code m) : E := ∑ i, z i • (U i : E)
def mass (z : Code m) : ℝ := ∑ i, z i
def cost (lam : ℝ) (y : E) (U : Dict E m) (z : Code m) : ℝ :=
  ‖y - fit U z‖ ^ 2 / 2 + lam * mass z
def loss (lam : ℝ) (y : E) (U : Dict E m) : ℝ :=
  sInf (cost lam y U '' Ici 0)
def Minimizes (lam : ℝ) (y : E) (U : Dict E m) (z : Code m) : Prop :=
  0 ≤ z ∧ cost lam y U z = loss lam y U
end
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}
variable {v : E}
def Feasible (lam : ℝ) (U : Dict E m) (v : E) : Prop := ∀ i, ⟪v, (U i : E)⟫ ≤ lam
def Tight (lam : ℝ) (U : Dict E m) (v : E) (z : Code m) : Prop :=
  ∀ i, 0 < z i → ⟪v, (U i : E)⟫ = lam
end
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}
def direction (y : E) : E := ‖y‖⁻¹ • y
def radial (lam r : ℝ) : ℝ := r ^ 2 / ((2 : ℕ) : ℝ) - max (r - lam) 0 ^ 2 / ((2 : ℕ) : ℝ)
end
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
def Moment (μ : Measure E) : Prop := Integrable (fun y => ‖y‖ ^ 2) μ
def objective (lam : ℝ) (μ : Measure E) (U : Dict E m) : ℝ :=
  ∫ y, loss lam y U ∂μ
def benchmark (lam : ℝ) (μ : Measure E) : ℝ := ∫ y, radial lam ‖y‖ ∂μ
def Optimal (lam : ℝ) (μ : Measure E) (U : Dict E m) : Prop :=
  ∀ V : Dict E m, objective lam μ U ≤ objective lam μ V
def Live (lam : ℝ) (μ : Measure E) (U : Dict E m) (j : Fin m) : Prop :=
  ∃ A : Set E, MeasurableSet A ∧ 0 < μ A ∧ ∀ y ∈ A, ∃ z, Minimizes lam y U z ∧ 0 < z j
def Required (lam : ℝ) (μ : Measure E) (U : Dict E m) (j : Fin m) : Prop :=
  ∃ A : Set E, MeasurableSet A ∧ 0 < μ A ∧ ∀ y ∈ A, ∀ z, Minimizes lam y U z → 0 < z j
end
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {A : Finset (Dir E)}
def ray (lam : ℝ) (u : Dir E) : Set E := {y | lam < ‖y‖ ∧ (u : E) = direction y}
/-- A list of positive-mass directions exhausting the high-amplitude event a.s.
    No discreteness is required for the radii or the law below the threshold. -/
def ActiveRays (lam : ℝ) (μ : Measure E) (A : Finset (Dir E)) : Prop :=
  (∀ᵐ y ∂μ, lam < ‖y‖ → ∃ u ∈ A, (u : E) = direction y) ∧
  ∀ u ∈ A, 0 < μ (ray lam u)
def FitsBudget (lam : ℝ) (μ : Measure E) (m : ℕ) : Prop :=
  ∃ A : Finset (Dir E), ActiveRays lam μ A ∧ A.card ≤ m
end
section
abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin n)
def iid (n : ℕ) (v : ℝ≥0) := Measure.pi fun _ : Fin n => gaussianReal 0 v
def noisy (μ : Measure (Ambient n)) (v : ℝ≥0) :=
  (μ.prod (iid n v)).map (fun p => p.1 + WithLp.toLp ((2 : ℕ) : ENNReal) p.2)
end
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}
def supp (z : Code m) := Finset.univ.filter fun i => 0 < z i
def extend (J : Finset (Fin m)) (c : J → ℝ) : Code m :=
  fun i => if h : i ∈ J then c ⟨i,h⟩ else 0
def synth (U : Dict E m) (J : Finset (Fin m)) (c : J → ℝ) : E :=
  ∑ j, c j • (U j : E)
end
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}
open Matrix
def gram (U : Dict E m) (J : Finset (Fin m)) : Matrix J J ℝ :=
  Matrix.of fun i j => ⟪(U i:E), (U j:E)⟫
def rhs (lam : ℝ) (y : E) (U : Dict E m) (J : Finset (Fin m)) : J → ℝ :=
  fun i => ⟪(U i:E),y⟫ - lam
def weights (lam : ℝ) (y : E) (U : Dict E m) (J : Finset (Fin m)) :=
  (gram U J)⁻¹ *ᵥ rhs lam y U J
def correction (lam : ℝ) (y : E) (U : Dict E m) (J : Finset (Fin m)) :=
  rhs lam y U J ⬝ᵥ weights lam y U J
def Accept (lam : ℝ) (y : E) (U : Dict E m) (J : Finset (Fin m)) : Prop :=
  LinearIndependent ℝ (fun i : J => (U i : E)) ∧ 0 ≤ weights lam y U J ∧
    Feasible lam U (y - synth U J (weights lam y U J))
end
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}
open Matrix
abbrev Gate (m : ℕ) := Σ J : Finset (Fin m), J ⊕ Fin m
def gate (lam : ℝ) (U : Dict E m) (g : Gate m) (y : E) : ℝ :=
  match g with
  | ⟨J,.inl j⟩ => weights lam y U J j
  | ⟨J,.inr j⟩ => lam - ⟪y - synth U J (weights lam y U J),(U j:E)⟫
abbrev Pattern (m : ℕ) := Gate m → Bool
def cell (lam : ℝ) (U : Dict E m) (p : Pattern m) : Set E :=
  {y | ∀ g, p g = true ↔ 0 ≤ gate lam U g y}
end
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}
open scoped Classical
variable {A : Finset (Dir E)} {V : Dict E m} {ε : ℝ}
def Recovers (V U : Dict E m) (ε : ℝ) :=
  ∃ τ : Equiv.Perm (Fin m), ∀ i, 1 - ε ≤ ⟪(U (τ i) : E), (V i : E)⟫
def capUnion (V : Dict E m) (ε : ℝ) (I : Finset (Fin m)) (u : Dir E) :=
  ∃ i ∈ I, 1 - ε ≤ ⟪(u : E), (V i : E)⟫
def slotsIn (U : Dict E m) (P : Dir E → Prop) :=
  Finset.univ.filter fun j => P (U j)
def needed (A : Finset (Dir E)) (m : ℕ) (P : Dir E → Prop) :=
  (A.filter P).card + if ∀ u, P u then m - A.card else 0
end
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}
variable {u v : Dir E} {ε δ : ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
def wedge (u v : Dir E) (δ : ℝ) : Set E :=
  {x | ∃ a b : ℝ, δ ≤ a ∧ δ ≤ b ∧ x = a • (u : E) + b • (v : E)}
def Q (u v w : Dir E) (ε δ : ℝ) :=
  max (Metric.infDist (w:E) (wedge u v δ) - ε)
    (max (⟪(w:E),(u:E)⟫ - 1 + δ) (⟪(w:E),(v:E)⟫ - 1 + δ))
def Merges (u v w : Dir E) (ε δ : ℝ) :=
  (∃ a b : ℝ, δ ≤ a ∧ δ ≤ b ∧ dist (w:E) (a • (u:E) + b • (v:E)) ≤ ε) ∧
    ⟪(w:E),(u:E)⟫ ≤ 1 - δ ∧ ⟪(w:E),(v:E)⟫ ≤ 1 - δ
def LiveMerge (lam : ℝ) (μ : Measure E) (V U : Dict E m) (ε δ : ℝ) :=
  ∃ j, Live lam μ U j ∧ ∃ i k, i < k ∧ Merges (V i) (V k) (U j) ε δ
end
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}
open scoped Classical
section
variable {I X : Type*} [Fintype I] [Nonempty I] [PseudoMetricSpace X]
def least (f : I → X → ℝ) (x : X) := Finset.univ.inf' Finset.univ_nonempty fun i => f i x
def most (f : I → X → ℝ) (x : X) := Finset.univ.sup' Finset.univ_nonempty fun i => f i x
end
/-- Minimum over permutations of the worst deficit, equivalently 1-ε minus
    the best possible worst alignment. -/
def recoverScore [NeZero m] (V : Dict E m) (ε : ℝ) : Dict E m → ℝ :=
  least fun τ : Equiv.Perm (Fin m) => most fun i U => 1 - ε - ⟪(U (τ i) : E),(V i : E)⟫
abbrev Triple (m : ℕ) := Fin m × {p : Fin m × Fin m // p.1 < p.2}
theorem triple_exists (hm : 2 ≤ m) : Nonempty (Triple m) :=
  ⟨⟨⟨0,by omega⟩, ⟨(⟨0,by omega⟩,⟨1,by omega⟩),by simp⟩⟩⟩
def mergeScore (V : Dict E m) (ε δ : ℝ) (hm : 2 ≤ m) : Dict E m → ℝ :=
  letI := triple_exists hm
  least fun t : Triple m => fun U => Q (V t.2.val.1) (V t.2.val.2) (U t.1) ε δ
end
section
def tau (l : ℕ) := ((1 : ℝ)/2)^l
end
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}
variable {W : Dict E m} {r B t : ℝ}
def mesh (lam B t : ℝ) := min t (min (lam * t / (B + 1)^3) (2 * lam * √t / (B + 1)^2))
end
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {B t : ℝ}
def tail (B : ℝ) (y : E) := if B < ‖y‖ then ‖y‖ ^ 2 / 2 else 0
structure Rounded (μ : Measure E) (t : ℝ) where
  B : ℝ
  cutoff : 1 ≤ B
  omitted : (∫ y, tail B y ∂μ) ≤ t / 2
  R : E → E
  meas : Measurable R
  finite : (range R).Finite
  discard : ∀ y, B < ‖y‖ → R y = 0
  close : ∀ y, ‖y‖ ≤ B → dist y (R y) ≤ t / (2 * (B + 1))
end
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
variable [IsProbabilityMeasure μ]
variable [FiniteDimensional ℝ E] [Nonempty (Dir E)]
/-- Any rounded law and dictionary net with the precise paper tolerances.
    Dictionaries carry the max of the Euclidean column distances. -/
structure Scheme (lam : ℝ) (μ : Measure E) (m : ℕ) where
  P : ∀ l, Rounded μ (tau l)
  D : ℕ → Finset (Dict E m)
  cover : ∀ l U, ∃ W ∈ D l, dist U W ≤ mesh lam (P l).B (tau l)
/-- The original finite sum with masses of the cells, not a black-box
    oracle for the population objective. -/
def Scheme.costAt (S : Scheme lam μ m) (l : ℕ) (U : Dict E m) :=
  ∑ x ∈ (S.P l).finite.toFinset, μ.real {y | (S.P l).R y = x} * loss lam x U
def Scheme.Test (S : Scheme lam μ m) (s : Dict E m → ℝ) :=
  ∀ j : ℕ, 1 ≤ j → ∃ l : ℕ, 1 ≤ l ∧ ∃ V ∈ S.D l, (∀ W ∈ S.D l, S.costAt l V ≤ S.costAt l W) ∧
    ∀ W ∈ S.D l, 1 / (j:ℝ) - mesh lam (S.P l).B (tau l) ≤ s W →
      S.costAt l V + tau l < S.costAt l W - 2 * tau l
end
abbrev RawNoise (n : ℕ) := Fin n → ℝ
namespace Algebraic
theorem euclidean_product {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x,y⟫ = ∑ i, x i * y i := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
end Algebraic

namespace Table
section
open scoped Classical
variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {w : ι → ℝ}
def law (w : ι → ℝ) : Measure ι :=
  ∑ i, ENNReal.ofReal (w i) • Measure.dirac i
end
end Table

namespace Sparse
section
variable {n m : ℕ} {v : ℝ≥0} {lam : ℝ} {μ : Measure (Ambient n)}
scoped instance supportMeas (m : ℕ) : MeasurableSpace (Finset (Fin m)) := ⊤
scoped instance supportSingle (m : ℕ) : MeasurableSingletonClass (Finset (Fin m)) :=
  ⟨fun _ => trivial⟩
abbrev Sample (m : ℕ) := Finset (Fin m) × Code m
variable {V U : Dict (Ambient n) m} {π : Measure (Finset (Fin m))} {ν : Measure ℝ}
    [IsProbabilityMeasure π] [IsProbabilityMeasure ν]
/-- The full iid table is sampled independently of the support.
    Unused entries are integrated out; no restriction on the support size is needed. -/
def joint (π : Measure (Finset (Fin m))) (ν : Measure ℝ) : Measure (Sample m) :=
  π.prod (Measure.pi fun _ => ν)
instance : IsProbabilityMeasure (joint π ν) := by unfold joint; infer_instance
def signal (V : Dict (Ambient n) m) (ω : Sample m) :=
  ∑ i ∈ ω.1, ω.2 i • (V i:Ambient n)
def law (V : Dict (Ambient n) m) (π : Measure (Finset (Fin m))) (ν : Measure ℝ) :=
  (joint π ν).map (signal V)
end
end Sparse

namespace Trials
section
abbrev D := Dir (Ambient 2)
theorem planar_coordinates_unit (x y : ℝ) (h : x^2 + y^2 = 1) :
    (WithLp.toLp ((2 : ℕ) : ENNReal) ![x,y] : Ambient 2) ∈ (Metric.sphere (0 : Ambient 2) 1 : Set (Ambient 2)) := by
    change (WithLp.toLp 2 ![x,y] : Ambient 2) ∈ Metric.sphere 0 1
    rw [Metric.mem_sphere,dist_zero_right]
    have hs := real_inner_self_eq_norm_sq (WithLp.toLp 2 ![x,y] : Ambient 2)
    rw [Algebraic.euclidean_product,Fin.sum_univ_two] at hs
    change x*x+y*y = ‖(WithLp.toLp 2 ![x,y] : Ambient 2)‖^2 at hs
    nlinarith [norm_nonneg (WithLp.toLp 2 ![x,y] : Ambient 2)]
def planar (x y : ℝ) (h : x^2 + y^2 = 1) : D :=
  ⟨WithLp.toLp ((2 : ℕ) : ENNReal) ![x,y], planar_coordinates_unit x y h⟩
def xray : D := planar 1 0 (by norm_num)
def yray : D := planar 0 1 (by norm_num)
end
end Trials

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}
variable {u v : Dir E} {w : E} {c a b d h ε : ℝ}
structure Bisector (u v : Dir E) (c : ℝ) (w : E) : Prop where
  pos : 0 < c
  small : c < 1
  unit : ‖w‖ = 1
  eq : (u:E) + (v:E) = (2*c) • w
end
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}
variable [MeasurableSpace E] [BorelSpace E] {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → E} {ν : Measure Ω} [IsFiniteMeasure ν]
/-- Positive mass of a literal sample event and of the same atom on it.
The observation set B can be pulled back and intersected with the event A,
so this retains the event information even when X has collisions. -/
def UsedOn (lam : ℝ) (X : Ω → E) (ν : Measure Ω) (A : Set Ω) (U : Dict E m) (j : Fin m) :=
  ∃ B : Set E, MeasurableSet B ∧ 0 < ν (A ∩ X ⁻¹' B) ∧
    ∀ y ∈ B, ∃ z, Minimizes lam y U z ∧ 0 < z j
end
namespace Sparse
section
open scoped Sparse
variable {n m : ℕ}
def select (S : Finset (Fin m)) (I : Set ℝ) : Set (Sample m) :=
  {S} ×ˢ (univ.pi fun i : Fin m => if i ∈ S then I else univ)
def excess (lam : ℝ) (μ : Measure (Ambient n)) (T : Dict (Ambient n) m) :=
  ∫ y, loss lam y T - radial lam ‖y‖ ∂μ
end
end Sparse
section
open Sparse
open scoped Sparse
variable {n m : ℕ} {v : ℝ≥0} {lam : ℝ} {μ : Measure (Ambient n)}
end
namespace Sparse
section
open Sparse
open scoped Sparse
variable {n m : ℕ} {v : ℝ≥0} {lam : ℝ} {μ : Measure (Ambient n)}
variable {V U : Dict (Ambient n) m} {π : Measure (Finset (Fin m))} {ν : Measure ℝ}
    [IsProbabilityMeasure π] [IsProbabilityMeasure ν]
variable {a h ε c γ : ℝ} {i l : Fin m} {w : Ambient n}
end
end Sparse
namespace Sparse
section
open Sparse
open scoped Sparse
variable {n m : ℕ} {v : ℝ≥0} {lam : ℝ} {μ : Measure (Ambient n)}
variable {V U : Dict (Ambient n) m} {π : Measure (Finset (Fin m))} {ν : Measure ℝ}
    [IsProbabilityMeasure π] [IsProbabilityMeasure ν]
variable {a h ε c γ : ℝ} {i l : Fin m} {w : Ambient n}
end
end Sparse
namespace Trials
section
open scoped Classical Sparse
variable {n m q : ℕ}
/-- A finite design with equiprobable singletons and equiprobable labelled pairs. -/
structure Design (m q : ℕ) where
  a : ℝ
  b : ℝ
  apos : 0 < a
  bpos : 0 < b
  total : m*a + q*b = 1
  L : Fin q → Fin m
  R : Fin q → Fin m
  ne : ∀ i, L i ≠ R i
variable {q : ℕ} (T : Design m q) (V U : Dict (Ambient n) m)
abbrev Sample (m q : ℕ) := Fin m ⊕ Fin q
scoped instance sampleSpace (m q : ℕ) : MeasurableSpace (Sample m q) := ⊤
scoped instance sampleSingle (m q : ℕ) : MeasurableSingletonClass (Sample m q) :=
  ⟨fun _ => trivial⟩
def prob : Sample m q → ℝ
  | .inl _ => T.a
  | .inr _ => T.b
def supp : Sample m q → Finset (Fin m)
  | .inl i => {i}
  | .inr s => {T.L s, T.R s}
def joint (s : Fin q) := (V (T.L s):Ambient n) + (V (T.R s):Ambient n)
def obs : Sample m q → Ambient n
  | .inl i => V i
  | .inr s => joint T V s
def table := Table.law (prob T)
def law := (table T).map (obs T V)
def supports := (table T).map (supp T)
end
section
open scoped Classical Sparse
variable {n m q : ℕ}
variable (T : Design m q) (i j : Fin m)
def p := (supports T).real {S | i ∈ S}
def psolo := (supports T).real {{i}}
def pp := (supports T).real {S | i ∈ S ∧ j ∈ S}
def soloRate := psolo T i / p T i
def cond := pp T i j / p T i
end
section
open scoped Classical Sparse
variable {n m q : ℕ}
def r : ℝ := Real.sqrt ((2 : ℕ) : ℝ)
theorem r_sqrt_arg_nonnegative : 0 ≤ ((2 : ℕ) : ℝ) := by positivity
theorem r2 : r^2 = 2 := Real.sq_sqrt r_sqrt_arg_nonnegative
theorem rlo : 7/5 < r := by
  have h₀ : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  nlinarith [r2]
theorem rhi : r < 3/2 := by nlinarith [r2]
theorem rp : 0 < r := by linarith [rlo]
theorem rr : r*r = 2 := by linarith [r2]
end
namespace Antipodes
section
open scoped Classical Sparse
variable {n m q : ℕ}
def innerPair : Design 4 2 where
  a := 1/10000
  b := 9996/20000
  apos := by norm_num
  bpos := by norm_num
  total := by norm_num
  L := ![0,2]
  R := ![1,3]
  ne := by decide
def crossPair : Design 4 2 := { innerPair with L := ![0,1], R := ![2,3], ne := by decide }
end
end Antipodes
namespace Planes
section
open scoped Classical Sparse
variable {n m q : ℕ}
def innerPair : Design 6 2 where
  a := 1/10000
  b := 9994/20000
  apos := by norm_num
  bpos := by norm_num
  total := by norm_num
  L := ![0,2]
  R := ![1,3]
  ne := by decide
def crossPair : Design 6 2 := { innerPair with L := ![0,1], R := ![2,3], ne := by decide }
end
end Planes
namespace Antipodes
section
open scoped Classical Sparse
variable {n m q : ℕ}
def nx : D := planar (-1) 0 (by norm_num)
def ny : D := planar 0 (-1) (by norm_num)
def A : Dict (Ambient 2) 4 := ![xray,nx,yray,ny]
theorem w_exact_unit : (r/((2 : ℕ) : ℝ))^2+(r/((2 : ℕ) : ℝ))^2=1 := by nlinarith [r2]
def w : D := planar (r/((2 : ℕ) : ℝ)) (r/((2 : ℕ) : ℝ)) w_exact_unit
theorem nw_exact_unit : (-r/((2 : ℕ) : ℝ))^2+(-r/((2 : ℕ) : ℝ))^2=1 := by nlinarith [r2]
def nw : D := planar (-r/((2 : ℕ) : ℝ)) (-r/((2 : ℕ) : ℝ)) nw_exact_unit
end
end Antipodes
namespace Antipodes
section
open scoped Classical Sparse
variable {n m q : ℕ}
def target : Dict (Ambient 2) 2 := ![w,nw]
end
end Antipodes
namespace Planes
section
open scoped Classical Sparse
variable {n m q : ℕ}
theorem v_coordinates_unit (a b c d : ℝ) (h : a*a+b*b+c*c+d*d=1) :
    (WithLp.toLp ((2 : ℕ) : ENNReal) ![a,b,c,d] : Ambient 4) ∈
      (Metric.sphere (0 : Ambient 4) 1 : Set (Ambient 4)) := by
    change (WithLp.toLp 2 ![a,b,c,d] : Ambient 4) ∈ Metric.sphere 0 1
    rw [Metric.mem_sphere,dist_zero_right]
    have hs := real_inner_self_eq_norm_sq (WithLp.toLp 2 ![a,b,c,d] : Ambient 4)
    rw [Algebraic.euclidean_product] at hs
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at hs
    change a*a+(b*b+(c*c+d*d)) = ‖(WithLp.toLp 2 ![a,b,c,d]:Ambient 4)‖^2 at hs
    nlinarith [norm_nonneg (WithLp.toLp 2 ![a,b,c,d]:Ambient 4)]
def v (a b c d : ℝ) (h : a*a+b*b+c*c+d*d=1) : Dir (Ambient 4) :=
  ⟨WithLp.toLp ((2 : ℕ) : ENNReal) ![a,b,c,d], v_coordinates_unit a b c d h⟩
def a1 := v (3/5) (4/5) 0 0 (by norm_num)
def a2 := v (3/5) (-4/5) 0 0 (by norm_num)
def a3 := v 0 0 (3/5) (4/5) (by norm_num)
def a4 := v 0 0 (3/5) (-4/5) (by norm_num)
def a5 := v 1 0 0 0 (by norm_num)
def a6 := v 0 0 1 0 (by norm_num)
def w := v (3*r/10) (4*r/10) (3*r/10) (4*r/10) (by nlinarith [r2])
def w' := v (3*r/10) (-4*r/10) (3*r/10) (-4*r/10) (by nlinarith [r2])
def A : Dict (Ambient 4) 6 := ![a1,a2,a3,a4,a5,a6]
def target : Dict (Ambient 4) 2 := ![w,w']
end
end Planes
namespace Triangle
section
open scoped Classical Sparse
variable {n m q : ℕ}
def T₁ : Design 3 1 where
  a := 1/1000
  b := 997/1000
  apos := by norm_num
  bpos := by norm_num
  total := by norm_num
  L := fun _ => 0
  R := fun _ => 1
  ne := fun _ => by decide
theorem t_exact_unit : (((3 : ℕ) : ℝ)/((5 : ℕ) : ℝ))^2+(((4 : ℕ) : ℝ)/((5 : ℕ) : ℝ))^2=1 := by norm_num
def t : D := planar (((3 : ℕ) : ℝ)/((5 : ℕ) : ℝ)) (((4 : ℕ) : ℝ)/((5 : ℕ) : ℝ)) t_exact_unit
theorem tprime_exact_unit : (((3 : ℕ) : ℝ)/((5 : ℕ) : ℝ))^2+(-((4 : ℕ) : ℝ)/((5 : ℕ) : ℝ))^2=1 := by norm_num
def t' : D := planar (((3 : ℕ) : ℝ)/((5 : ℕ) : ℝ)) (-((4 : ℕ) : ℝ)/((5 : ℕ) : ℝ)) tprime_exact_unit
theorem s_exact_unit : (-((3 : ℕ) : ℝ)/((5 : ℕ) : ℝ))^2+(((4 : ℕ) : ℝ)/((5 : ℕ) : ℝ))^2=1 := by norm_num
def s : D := planar (-((3 : ℕ) : ℝ)/((5 : ℕ) : ℝ)) (((4 : ℕ) : ℝ)/((5 : ℕ) : ℝ)) s_exact_unit
def A : Dict (Ambient 2) 3 := ![t,t',xray]
def B : Dict (Ambient 2) 3 := ![t,s,xray]
end
end Triangle
namespace Two
section
open scoped Classical Sparse
variable {n m q : ℕ}
def T₂ : Design 2 1 where
  a := 1/100000
  b := 99998/100000
  apos := by norm_num
  bpos := by norm_num
  total := by norm_num
  L := fun _ => 0
  R := fun _ => 1
  ne := fun _ => by decide
theorem t_exact_unit : (((12 : ℕ) : ℝ)/((13 : ℕ) : ℝ))^2+(((5 : ℕ) : ℝ)/((13 : ℕ) : ℝ))^2=1 := by norm_num
def t : D := planar (((12 : ℕ) : ℝ)/((13 : ℕ) : ℝ)) (((5 : ℕ) : ℝ)/((13 : ℕ) : ℝ)) t_exact_unit
theorem tprime_coordinates_unit :
    (((12 : ℕ) : ℝ) / ((13 : ℕ) : ℝ)) ^ 2 +
    (-((5 : ℕ) : ℝ) / ((13 : ℕ) : ℝ)) ^ 2 = 1 := by norm_num

def t' : D := planar (((12 : ℕ) : ℝ) / ((13 : ℕ) : ℝ))
  (-((5 : ℕ) : ℝ) / ((13 : ℕ) : ℝ)) tprime_coordinates_unit
theorem s_exact_unit : (-((12 : ℕ) : ℝ)/((13 : ℕ) : ℝ))^2+(((5 : ℕ) : ℝ)/((13 : ℕ) : ℝ))^2=1 := by norm_num
def s : D := planar (-((12 : ℕ) : ℝ)/((13 : ℕ) : ℝ)) (((5 : ℕ) : ℝ)/((13 : ℕ) : ℝ)) s_exact_unit
def A : Dict (Ambient 2) 2 := ![t,t']
def B : Dict (Ambient 2) 2 := ![t,s]
def penalty : ℝ := ((4 : ℕ) : ℝ)/((5 : ℕ) : ℝ)
end
end Two
section
open scoped Sparse Classical
variable {lam : ℝ}
variable {n m q : ℕ} (T : Design m q) (V : Dict (Ambient n) m)
theorem physical : noisy (Sparse.law V (supports T) (Measure.dirac 1)) 0 = law T V := by sorry
end
namespace Triangle
section
open scoped Sparse Classical
variable {lam : ℝ}
variable {W : Dict (Ambient 2) 3}
theorem same : (∀ i j, |⟪(A i:Ambient 2),(A j:Ambient 2)⟫| = |⟪(B i:Ambient 2),(B j:Ambient 2)⟫|) ∧
    (∀ i j, i ≠ j → |⟪(A i:Ambient 2),(A j:Ambient 2)⟫| ≤ 3/5) ∧
    |⟪(A 0:Ambient 2),(A 2:Ambient 2)⟫| = 3/5 := by sorry
end
end Triangle
namespace Triangle
section
open scoped Sparse Classical
variable {lam : ℝ}
variable {W : Dict (Ambient 2) 3}
theorem exact_A (hl : 0 < lam) (hl' : lam ≤ 1/2) (hu : Optimal lam (law T₁ A) W) :
    (∃ τ : Equiv.Perm (Fin 3), ∀ i, W (τ i) = A i) ∧ LiveMerge lam (law T₁ A) A W 0 (1/10) := by sorry
end
end Triangle
namespace Triangle
section
open scoped Sparse Classical
variable {lam : ℝ}
variable {W : Dict (Ambient 2) 3}
theorem obstruct_B (hl : 0 < lam) (hl' : lam ≤ 1/2) (hu : Optimal lam (law T₁ B) W) :
    (∃ j, Live lam (law T₁ B) W j ∧ ‖(W j:Ambient 2)-(yray:Ambient 2)‖ < 1/10) ∧
    ¬ Recovers B W (1/10) ∧ LiveMerge lam (law T₁ B) B W 0 (1/10) := by sorry
end
end Triangle
namespace Planes
section
open scoped Sparse Classical
variable {lam : ℝ}
variable {W : Dict (Ambient 4) 6}
theorem same :
    (∀ i, p innerPair i = p crossPair i ∧ soloRate innerPair i = soloRate crossPair i) ∧
    ∃ c, IsGreatest {c | ∃ i j : Fin 6, i ≠ j ∧ cond innerPair i j = c} c ∧
         IsGreatest {c | ∃ i j : Fin 6, i ≠ j ∧ cond crossPair i j = c} c := by sorry
end
end Planes
namespace Planes
section
open scoped Sparse Classical
variable {lam : ℝ}
variable {W : Dict (Ambient 4) 6}
theorem exact_recovery (hl : 0 < lam) (hl' : lam ≤ 1/2) (hu : Optimal lam (law innerPair A) W) :
    ∃ τ : Equiv.Perm (Fin 6), ∀ i, W (τ i) = A i := by sorry
end
end Planes
namespace Planes
section
open scoped Sparse Classical
variable {lam : ℝ}
variable {W : Dict (Ambient 4) 6}
theorem near (hl : 0 < lam) (hl' : lam ≤ 1/2) (hu : Optimal lam (law crossPair A) W)
    (i : Fin 2) :
    ∃ j, Live lam (law crossPair A) W j ∧ ‖(W j:Ambient 4)-(target i:Ambient 4)‖ < 3/20 := by sorry
end
end Planes
namespace Planes
section
open scoped Sparse Classical
variable {lam : ℝ}
variable {W : Dict (Ambient 4) 6}
theorem obstruct (hl : 0 < lam) (hl' : lam ≤ 1/2) (hu : Optimal lam (law crossPair A) W) :
    ¬ Recovers A W (1/10) := by sorry
end
end Planes
namespace Antipodes
section
open scoped Sparse Classical
variable {lam : ℝ}
variable {W : Dict (Ambient 2) 4}
theorem same :
    (∀ i, p innerPair i = p crossPair i ∧ soloRate innerPair i = soloRate crossPair i) ∧
    ∃ c, IsGreatest {c | ∃ i j : Fin 4, i ≠ j ∧ cond innerPair i j = c} c ∧
         IsGreatest {c | ∃ i j : Fin 4, i ≠ j ∧ cond crossPair i j = c} c := by sorry
end
end Antipodes
namespace Antipodes
section
open scoped Sparse Classical
variable {lam : ℝ}
variable {W : Dict (Ambient 2) 4}
theorem no_merge (hl : 0 < lam) (hl' : lam ≤ 1/2) (hu : Optimal lam (law innerPair A) W) :
    (∃ τ : Equiv.Perm (Fin 4), ∀ i, W (τ i) = A i) ∧
    ∀ ε δ : ℝ, ε < 1 → 0 < δ → ¬ LiveMerge lam (law innerPair A) A W ε δ := by sorry
end
end Antipodes
namespace Antipodes
section
open scoped Sparse Classical
variable {lam : ℝ}
variable {W : Dict (Ambient 2) 4}
theorem near (hl : 0 < lam) (hl' : lam ≤ 1/2) (hu : Optimal lam (law crossPair A) W)
    (i : Fin 2) :
    ∃ j, Live lam (law crossPair A) W j ∧ ‖(W j:Ambient 2)-(target i:Ambient 2)‖ < 1/10 := by sorry
end
end Antipodes
namespace Antipodes
section
open scoped Sparse Classical
variable {lam : ℝ}
variable {W : Dict (Ambient 2) 4}
theorem forced_merge (hl : 0 < lam) (hl' : lam ≤ 1/2) (hu : Optimal lam (law crossPair A) W) :
    LiveMerge lam (law crossPair A) A W 0 (1/10) ∧ ¬ Recovers A W (1/10) := by sorry
end
end Antipodes
namespace Two
section
open scoped Sparse Classical
variable {lam : ℝ}
variable {W : Dict (Ambient 2) 2}
theorem same : (∀ i j, |⟪(A i:Ambient 2),(A j:Ambient 2)⟫| = |⟪(B i:Ambient 2),(B j:Ambient 2)⟫|) ∧
    ∀ i j, i ≠ j → |⟪(B i:Ambient 2),(B j:Ambient 2)⟫| = 119/169 := by sorry
end
end Two
namespace Two
section
open scoped Sparse Classical
variable {lam : ℝ}
variable {W : Dict (Ambient 2) 2}
theorem no_merge (hu : Optimal penalty (law T₂ B) W) :
    (∃ τ : Equiv.Perm (Fin 2), ∀ i, W (τ i) = B i) ∧
    ∀ ε δ : ℝ, 0 < δ → ¬ LiveMerge penalty (law T₂ B) B W ε δ := by sorry
end
end Two
namespace Two
section
open scoped Sparse Classical
variable {lam : ℝ}
variable {W : Dict (Ambient 2) 2}
theorem forced_merge (hu : Optimal penalty (law T₂ A) W) :
    LiveMerge penalty (law T₂ A) A W 0 (1/20) ∧ ¬ Recovers A W (1/20) := by sorry
end
end Two
namespace Triangle
section
open scoped Sparse Classical
variable {lam : ℝ}
variable {W : Dict (Ambient 2) 3}
theorem margin (hl : 0 < lam) (hl' : lam ≤ 1/2) :
    1667013*lam/792020000 ≤
      T₁.b * (lam * (1/(199/200:ℝ)-1) * (8/5-lam*(1+1/(199/200:ℝ))/2)) -
      T₁.a * (17*lam/5) := by sorry
end
end Triangle
end Trials
end Dictionary
