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
/-- The tolerance ε bounds distance to a combination of u and v. The margin δ
is a lower bound on each coefficient and on each deficit from alignment with w.
At δ = ε = 0 even w = u qualifies, using coefficients 1 and 0. A positive δ
requires both coefficients to be positive and excludes w = u and w = v. -/
def Merges (u v w : Dir E) (ε δ : ℝ) :=
  (∃ a b : ℝ, δ ≤ a ∧ δ ≤ b ∧ dist (w:E) (a • (u:E) + b • (v:E)) ≤ ε) ∧
    ⟪(w:E),(u:E)⟫ ≤ 1 - δ ∧ ⟪(w:E),(v:E)⟫ ≤ 1 - δ
/-- One learned slot meets the merge conditions for two distinct reference indices.
On a measurable set of positive measure, every observation has some minimizing
code with positive weight on that slot. This includes the zero-margin case above. -/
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
  ⟨⟨⟨0, Nat.zero_lt_of_lt (lt_of_lt_of_le Nat.one_lt_two hm)⟩,
    ⟨(⟨0, Nat.zero_lt_of_lt (lt_of_lt_of_le Nat.one_lt_two hm)⟩,
      ⟨1, lt_of_lt_of_le Nat.one_lt_two hm⟩), (show (0 : ℕ) < 1 from Nat.zero_lt_one)⟩⟩⟩
def mergeScore (V : Dict E m) (ε δ : ℝ) (hm : 2 ≤ m) : Dict E m → ℝ :=
  letI := triple_exists hm
  least fun t : Triple m => fun U => Q (V t.2.val.1) (V t.2.val.2) (U t.1) ε δ
end
section
def tau (l : ℕ) := ((1 : ℝ)/((2 : ℕ) : ℝ))^l
end
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}
variable {W : Dict E m} {r B t : ℝ}
def mesh (lam B t : ℝ) := min t (min (lam * t / (B + 1)^3) (((2 : ℕ) : ℝ) * lam * √t / (B + 1)^2))
end
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {B t : ℝ}
def tail (B : ℝ) (y : E) := if B < ‖y‖ then ‖y‖ ^ 2 / ((2 : ℕ) : ℝ) else 0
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
      S.costAt l V + tau l < S.costAt l W - ((2 : ℕ) : ℝ) * tau l
end
theorem scalar_minimum : ∀ {lam r : ℝ},
  0 < lam → 0 ≤ r → IsLeast ((fun t => Max.max (r - t) 0 ^ 2 / 2 + lam * t) '' Set.Ici 0) (Dictionary.radial lam r) := by sorry
theorem projected_residual : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {m : ℕ} {U : Dictionary.Dict E m}
  {y : E} {z : Dictionary.Code m} {d : ℝ},
  0 ≤ d →
    0 ≤ z →
      (∀ (i : Fin m), 0 < z i → Inner.inner ℝ (Dictionary.direction y) ↑(U i) ≤ d) →
        Max.max (‖y‖ - d * Dictionary.mass z) 0 ≤ ‖y - Dictionary.fit U z‖ := by sorry
theorem radial_bound : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {m : ℕ} {U : Dictionary.Dict E m}
  {y : E} {lam : ℝ}, 0 < lam → Dictionary.radial lam ‖y‖ ≤ Dictionary.loss lam y U := by sorry
theorem directional_bound : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {m : ℕ} {U : Dictionary.Dict E m}
  {y : E} {z : Dictionary.Code m} {lam d : ℝ},
  0 < lam →
    0 < d →
      0 ≤ z →
        (∀ (i : Fin m), 0 < z i → Inner.inner ℝ (Dictionary.direction y) ↑(U i) ≤ d) →
          Dictionary.radial (lam / d) ‖y‖ ≤ Dictionary.cost lam y U z := by sorry
theorem directional_gap : ∀ {lam r d : ℝ},
  0 < d →
    d ≤ 1 →
      0 < lam →
        lam ≤ d * r →
          Dictionary.radial (lam / d) r - Dictionary.radial lam r = lam * (1 / d - 1) * (r - lam * (1 + 1 / d) / 2) := by sorry
theorem radial_iff : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {m : ℕ} {U : Dictionary.Dict E m}
  {y : E} {lam : ℝ},
  0 < lam → (Dictionary.loss lam y U = Dictionary.radial lam ‖y‖ ↔ lam < ‖y‖ → ∃ i, ↑(U i) = Dictionary.direction y) := by sorry
theorem low_unique : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {m : ℕ} {U : Dictionary.Dict E m}
  {y : E} {z : Dictionary.Code m} {lam : ℝ}, 0 < lam → ‖y‖ ≤ lam → (Dictionary.Minimizes lam y U z ↔ z = 0) := by sorry
theorem used_on_ray : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {m : ℕ} {U : Dictionary.Dict E m}
  {y : E} {z : Dictionary.Code m} {lam : ℝ},
  0 < lam →
    Dictionary.Minimizes lam y U z →
      Dictionary.loss lam y U = Dictionary.radial lam ‖y‖ →
        ∀ (j : Fin m), 0 < z j → lam < ‖y‖ ∧ ↑(U j) = Dictionary.direction y := by sorry
theorem radial_residual_iff : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {m : ℕ} {U : Dictionary.Dict E m}
  {y : E} {z : Dictionary.Code m} {lam : ℝ},
  0 < lam →
    Dictionary.Minimizes lam y U z →
      (Dictionary.loss lam y U = Dictionary.radial lam ‖y‖ ↔ ‖y - Dictionary.fit U z‖ ≤ lam) := by sorry
theorem required_open : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {m : ℕ} {lam : ℝ},
  0 < lam →
    ∀ (U : Dictionary.Dict E m) (j : Fin m),
      IsOpen {y | ∀ (z : Dictionary.Code m), Dictionary.Minimizes lam y U z → 0 < z j} := by sorry
theorem optimal_exists : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {lam : ℝ} [inst_2 : MeasurableSpace E]
  [BorelSpace E] {μ : MeasureTheory.Measure E} [FiniteDimensional ℝ E] [Nonempty (Dictionary.Dir E)],
  0 < lam → Dictionary.Moment μ → ∀ (m : ℕ), ∃ U : Dictionary.Dict E m, Dictionary.Optimal lam μ U := by sorry
theorem unique_fit : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {m : ℕ} {U : Dictionary.Dict E m}
  {y : E} {z : Dictionary.Code m} {lam : ℝ} {w : Dictionary.Code m},
  0 < lam → Dictionary.Minimizes lam y U z → Dictionary.Minimizes lam y U w → Dictionary.fit U z = Dictionary.fit U w := by sorry
theorem kkt_iff : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {m : ℕ} {U : Dictionary.Dict E m}
  {y : E} {z : Dictionary.Code m} {lam : ℝ},
  0 < lam →
    0 ≤ z →
      (Dictionary.Minimizes lam y U z ↔
        Dictionary.Feasible lam U (y - Dictionary.fit U z) ∧ Dictionary.Tight lam U (y - Dictionary.fit U z) z) := by sorry
theorem finite_activity : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {m : ℕ} {lam : ℝ}
  [inst_2 : MeasurableSpace E] [BorelSpace E] {μ : MeasureTheory.Measure E} {A : Finset (Dictionary.Dir E)}
  [Nonempty (Dictionary.Dir E)],
  0 < lam →
    Dictionary.Moment μ →
      Dictionary.ActiveRays lam μ A →
        A.card ≤ m →
          (∃ U : Dictionary.Dict E m, Dictionary.Optimal lam μ U ∧ Dictionary.objective lam μ U = Dictionary.benchmark lam μ) ∧
            ∀ (U : Dictionary.Dict E m),
              (Dictionary.Optimal lam μ U ↔ ∀ u ∈ A, ∃ j, U j = u) ∧
                (Dictionary.Optimal lam μ U →
                  Dictionary.objective lam μ U = Dictionary.benchmark lam μ ∧
                    ∀ (j : Fin m), Dictionary.Live lam μ U j ↔ U j ∈ A) := by sorry
theorem excess_activity : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {m : ℕ} {U : Dictionary.Dict E m}
  {lam : ℝ} [inst_2 : MeasurableSpace E] [BorelSpace E] {μ : MeasureTheory.Measure E} [FiniteDimensional ℝ E],
  0 < lam →
    Dictionary.Moment μ →
      ¬Dictionary.FitsBudget lam μ m →
        Dictionary.Optimal lam μ U →
          Dictionary.benchmark lam μ < Dictionary.objective lam μ U ∧
            Function.Injective U ∧ ∀ (j : Fin m), Dictionary.Required lam μ U j := by sorry
theorem gaussian_corollary : ∀ {n m : ℕ} {v : NNReal} {lam : ℝ} {μ : MeasureTheory.Measure (Dictionary.Ambient n)}
  [MeasureTheory.IsProbabilityMeasure μ],
  Dictionary.Moment μ →
    2 ≤ n →
      0 < lam →
        v ≠ 0 →
          ∀ {U : Dictionary.Dict (Dictionary.Ambient n) m},
            Dictionary.Optimal lam (Dictionary.noisy μ v) U →
              Function.Injective U ∧ ∀ (j : Fin m), Dictionary.Required lam (Dictionary.noisy μ v) U j := by sorry
theorem sharp_padding : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ} {A : Finset (Dictionary.Dir E)}
  [Nonempty (Dictionary.Dir E)] (P : Dictionary.Dir E → Prop),
  A.card ≤ m → ∃ U : Dictionary.Dict E m, (∀ u ∈ A, ∃ i, U i = u) ∧ (Dictionary.slotsIn U P).card = Dictionary.needed A m P := by sorry
theorem finite_recovery : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {m : ℕ} {lam : ℝ}
  {A : Finset (Dictionary.Dir E)} [inst_2 : MeasurableSpace E] [BorelSpace E] [Nonempty (Dictionary.Dir E)]
  {μ : MeasureTheory.Measure E},
  0 < lam →
    Dictionary.Moment μ →
      Dictionary.ActiveRays lam μ A →
        A.card ≤ m →
          ∀ (V : Dictionary.Dict E m) (ε : ℝ),
            (∀ (U : Dictionary.Dict E m), Dictionary.Optimal lam μ U → Dictionary.Recovers V U ε) ↔
              ∀ (I : Finset (Fin m)), I.card ≤ Dictionary.needed A m (Dictionary.capUnion V ε I) := by sorry
theorem finite_merge : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {m : ℕ} {lam : ℝ}
  [inst_2 : MeasurableSpace E] [BorelSpace E] {μ : MeasureTheory.Measure E} [FiniteDimensional ℝ E]
  [Nonempty (Dictionary.Dir E)] {A : Finset (Dictionary.Dir E)},
  0 < lam →
    Dictionary.Moment μ →
      Dictionary.ActiveRays lam μ A →
        A.card ≤ m →
          ∀ (V : Dictionary.Dict E m) (ε δ : ℝ),
            (∀ (U : Dictionary.Dict E m), Dictionary.Optimal lam μ U → Dictionary.LiveMerge lam μ V U ε δ) ↔
              ∃ w ∈ A, ∃ i k, i < k ∧ Dictionary.Q (V i) (V k) w ε δ ≤ 0 := by sorry
theorem independent_optimum : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {m : ℕ} {lam : ℝ},
  0 < lam →
    ∀ (y : E) (U : Dictionary.Dict E m), ∃ z, Dictionary.Minimizes lam y U z ∧ LinearIndependent ℝ fun i : Dictionary.supp z => (U i : E) := by sorry
theorem accept_exists : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {m : ℕ} {lam : ℝ},
  0 < lam → ∀ (y : E) (U : Dictionary.Dict E m), ∃ J, Dictionary.Accept lam y U J := by sorry
theorem accept_minimizes : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {m : ℕ} {U : Dictionary.Dict E m}
  {y : E} {lam : ℝ} {J : Finset (Fin m)},
  0 < lam →
    Dictionary.Accept lam y U J → Dictionary.Minimizes lam y U (Dictionary.extend J (Dictionary.weights lam y U J)) := by sorry
theorem accept_value : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {m : ℕ} {U : Dictionary.Dict E m}
  {y : E} {lam : ℝ} {J : Finset (Fin m)},
  0 < lam → Dictionary.Accept lam y U J → Dictionary.loss lam y U = (‖y‖ ^ 2 - Dictionary.correction lam y U J) / 2 := by sorry
theorem truncated_moments : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {m : ℕ} {lam : ℝ}
  [inst_2 : MeasurableSpace E] [BorelSpace E] {μ : MeasureTheory.Measure E},
  0 < lam →
    Dictionary.Moment μ →
      ∀ (U : Dictionary.Dict E m),
        ∃ J : Dictionary.Pattern m → Finset (Fin m),
          (∀ (p : Dictionary.Pattern m), ∀ y ∈ Dictionary.cell lam U p, Dictionary.Accept lam y U (J p)) ∧
            Dictionary.objective lam μ U =
              ∑ p, ∫ (y : E) in Dictionary.cell lam U p, (‖y‖ ^ 2 - Dictionary.correction lam y U (J p)) / 2 ∂μ := by sorry
theorem dual_projection : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {m : ℕ} {U : Dictionary.Dict E m}
  {y : E} {z : Dictionary.Code m} {lam : ℝ},
  0 < lam →
    Dictionary.Minimizes lam y U z →
      Dictionary.Feasible lam U (y - Dictionary.fit U z) ∧
        ∀ (v : E), Dictionary.Feasible lam U v → ‖y - (y - Dictionary.fit U z)‖ ≤ ‖y - v‖ := by sorry
theorem loss_lipschitz : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {m : ℕ} {U : Dictionary.Dict E m}
  {y : E} {lam : ℝ} {x : E}, 0 < lam → |Dictionary.loss lam y U - Dictionary.loss lam x U| ≤ Max.max ‖y‖ ‖x‖ * ‖y - x‖ := by sorry
theorem recover_lip : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {m : ℕ} [inst_2 : NeZero m]
  (V : Dictionary.Dict E m) (ε : ℝ), LipschitzWith 1 (Dictionary.recoverScore V ε) := by sorry
theorem merge_lip : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {m : ℕ} (V : Dictionary.Dict E m)
  (ε δ : ℝ) (hm : 2 ≤ m), LipschitzWith 1 (Dictionary.mergeScore V ε δ hm) := by sorry
theorem scheme_exists : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {lam : ℝ} [inst_2 : MeasurableSpace E]
  [BorelSpace E] {μ : MeasureTheory.Measure E} [FiniteDimensional ℝ E],
  Dictionary.Moment μ → 0 < lam → ∀ (m : ℕ), Nonempty (Dictionary.Scheme lam μ m) := by sorry
theorem theorem_two : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {m : ℕ} {lam : ℝ}
  [inst_2 : MeasurableSpace E] [BorelSpace E] {μ : MeasureTheory.Measure E} [MeasureTheory.IsProbabilityMeasure μ]
  [FiniteDimensional ℝ E] [Nonempty (Dictionary.Dir E)],
  0 < lam →
    Dictionary.Moment μ →
      ∀ (S : Dictionary.Scheme lam μ m) {s : Dictionary.Dict E m → ℝ},
        LipschitzWith 1 s → ((∀ (U : Dictionary.Dict E m), Dictionary.Optimal lam μ U → s U ≤ 0) ↔ S.Test s) := by sorry
theorem recover_full : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {m : ℕ} {lam : ℝ}
  [inst_2 : MeasurableSpace E] [BorelSpace E] {μ : MeasureTheory.Measure E} [MeasureTheory.IsProbabilityMeasure μ]
  [FiniteDimensional ℝ E] [Nonempty (Dictionary.Dir E)] [inst_7 : NeZero m],
  0 < lam →
    Dictionary.Moment μ →
      ∀ (S : Dictionary.Scheme lam μ m) (V : Dictionary.Dict E m) (ε : ℝ),
        (∀ (U : Dictionary.Dict E m), Dictionary.Optimal lam μ U → Dictionary.Recovers V U ε) ↔
          S.Test (Dictionary.recoverScore V ε) := by sorry
theorem merge_full : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {m : ℕ} {lam : ℝ}
  [inst_2 : MeasurableSpace E] [BorelSpace E] {μ : MeasureTheory.Measure E} [MeasureTheory.IsProbabilityMeasure μ]
  [FiniteDimensional ℝ E] [Nonempty (Dictionary.Dir E)],
  0 < lam →
    Dictionary.Moment μ →
      ∀ (S : Dictionary.Scheme lam μ m),
        ¬Dictionary.FitsBudget lam μ m →
          ∀ (V : Dictionary.Dict E m) (ε δ : ℝ) (hm : 2 ≤ m),
            (∀ (U : Dictionary.Dict E m), Dictionary.Optimal lam μ U → Dictionary.LiveMerge lam μ V U ε δ) ↔
              S.Test (Dictionary.mergeScore V ε δ hm) := by sorry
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

namespace Tilt
section
open Trials Metric
open scoped Sparse
abbrev E := Ambient 2
abbrev N := RawNoise 2
abbrev Ξ (z : N) : E := WithLp.toLp ((2 : ℕ) : ENNReal) z
def truth : Dict E 2 := ![xray,yray]
def r : ℝ := Real.sqrt 3
theorem r2 : r^2 = 3 := Real.sq_sqrt (by norm_num)
theorem u_coordinates_exact_unit : (r/((2 : ℕ) : ℝ))^2 + (-1/((2 : ℕ) : ℝ))^2 = 1 := by nlinarith [r2]
def u := planar (r/((2 : ℕ) : ℝ)) (-1/((2 : ℕ) : ℝ)) u_coordinates_exact_unit
theorem w_coordinates_exact_unit : (-1/((2 : ℕ) : ℝ))^2 + (r/((2 : ℕ) : ℝ))^2 = 1 := by nlinarith [r2]
def w := planar (-1/((2 : ℕ) : ℝ)) (r/((2 : ℕ) : ℝ)) w_coordinates_exact_unit
def C : Dict E 2 := ![u,w]
def center : E := (-1/((3 : ℕ) : ℝ):ℝ) • (yray:E)
def disk : Set E := ball center (1/24)
def tail (x : ℝ) := (Ioi (1/((2 : ℕ) : ℝ):ℝ)).indicator (fun t => 1+t^2) x
def coins := Table.law (fun _ : Fin 2 => (1/((2 : ℕ) : ℝ):ℝ))
def events : Measure (Finset (Fin 2)) := coins.map (fun i => {i})
def base : Measure E := coins.map fun i => (truth i:E)
end
end Tilt

namespace Tilt
open Trials Metric
open scoped Sparse
variable {v : ℝ≥0} {lam : ℝ} {W : Dict E 2}
theorem physical : Sparse.law truth events (Measure.dirac 1) = base := by sorry
theorem low_cost (hl : 0 < lam) (h : Recovers truth W (1/200)) {z : E} (hz : z ∈ disk) :
    1/128 ≤ loss lam ((xray:E)+z) W := by sorry
theorem tail_integral (hv : 0 < (v:ℝ)) :
    (∫ z, tail ‖Ξ z‖ ∂iid 2 v) =
      (5/4+2*v) * Real.exp (-1/(8*v)) := by sorry
theorem cmp_cost (hl : 0 < lam) (i : Fin 2) {z : E} (hz : ‖z‖ ≤ 1/2) :
    loss lam ((truth i:E)+z) C ≤ lam * 6 := by sorry
theorem lower (hl : 0 < lam) (hv : 0 < (v:ℝ)) (h : Recovers truth W (1/200)) :
    Real.exp (-9/(128*v))/(294912*v) ≤ objective lam (noisy base v) W := by sorry
theorem upper (hl : 0 < lam) (hv : 0 < (v:ℝ)) (hv' : (v:ℝ) ≤ 1/400)
    (hc : lam ≤ Real.exp (-1/(8*v))) :
    objective lam (noisy base v) C < 19 * Real.exp (-1/(8*v)) := by sorry
theorem obstruction (hl : 0 < lam) (hv : 0 < (v:ℝ)) (hv' : (v:ℝ) ≤ 1/400)
    (hc : lam ≤ Real.exp (-1/(8*v)))
    (hu : Optimal lam (noisy (Sparse.law truth events (Measure.dirac 1)) v) W) :
    ¬ Recovers truth W (1/200) := by sorry
end Tilt

namespace Samples
section
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m N : ℕ} [MeasurableSpace E] [BorelSpace E]
def seen (lam : ℝ) (A : Finset (Dir E)) (X : Fin N → E) :=
  A.filter fun u => ∃ i, X i ∈ ray lam u
def draws (μ : Measure E) (N : ℕ) := Measure.pi fun _ : Fin N => μ
def occupancy (lam : ℝ) (μ : Measure E) (N : ℕ) (J : Finset (Dir E)) : ℝ :=
  ∑ K ∈ J.powerset, (-1 : ℝ) ^ (J.card - K.card) *
    (μ.real {x | ‖x‖ ≤ lam} + ∑ u ∈ K, μ.real (ray lam u)) ^ N
/-- Empirical frequency divided by the actual sample count. -/
def empirical (lam : ℝ) (X : Fin N → E) (U : Dict E m) :=
  (∑ i, loss lam (X i) U) / N
def Best (lam : ℝ) (X : Fin N → E) (U : Dict E m) : Prop :=
  ∀ W : Dict E m, empirical lam X U ≤ empirical lam X W
def passes (V : Dict E m) (ε : ℝ) (J : Finset (Dir E)) :=
  ∀ I : Finset (Fin m), I.card ≤ needed J m (capUnion V ε I)
def radius (lam B g : ℝ) := min 1 (min (((2 : ℕ) : ℝ)*lam/B) (g*lam/(((12 : ℕ) : ℝ)*B^3)))
def threshold (B g r η : ℝ) (d : ℕ) : ℝ :=
  ((8 : ℕ) : ℝ)*B^4/g^2*((d:ℝ)*Real.log (1+((2 : ℕ) : ℝ)/r) + Real.log (((8 : ℕ) : ℝ)/η))
end
end Samples

namespace Rare
section
open scoped Classical
open scoped Sparse
variable {t l : ℕ}
/-- The paper's k is l+1. The index zero is none. -/
abbrev Axis (t l : ℕ) := Option (Fin t × Fin l)
abbrev Atom (t l : ℕ) := Axis t l ⊕ Fin t
abbrev Event (t l : ℕ) := Atom t l ⊕ Fin t
abbrev dim (t l : ℕ) := 1+t*l
abbrev width (t l : ℕ) := 1+t*(l+1)
abbrev Space (t l : ℕ) := Ambient (dim t l)
abbrev center : Atom t l := Sum.inl none
abbrev partner (g : Fin t) (j : Fin l) : Atom t l := Sum.inl (some (g,j))
abbrev extra (g : Fin t) : Atom t l := Sum.inr g
def index : Axis t l ≃ Fin (dim t l) := Fintype.equivFinOfCardEq (by
  simp [Axis,dim,Nat.add_comm])
def pos : Atom t l ≃ Fin (width t l) := Fintype.equivFinOfCardEq (by
  unfold Atom Axis width
  rw [Fintype.card_sum, Fintype.card_option, Fintype.card_prod]
  simp only [Fintype.card_fin]
  calc
    t*l+1+t = (t*l+t)+1 :=
      (Nat.add_assoc (t*l) 1 t).trans
        ((congrArg (fun n : ℕ => t*l+n) (Nat.add_comm 1 t)).trans
          (Nat.add_assoc (t*l) t 1).symm)
    _ = 1+t*(l+1) :=
      (Nat.add_comm (t*l+t) 1).trans (congrArg (fun n : ℕ => 1+n) (Nat.mul_succ t l).symm))
def axis (i : Axis t l) : Dir (Space t l) :=
  ⟨EuclideanSpace.single (index i) 1,by simp⟩
theorem basis_inner (i j : Axis t l) :
    ⟪(axis i : Space t l),(axis j : Space t l)⟫ = if i = j then 1 else 0 := by
  change ⟪EuclideanSpace.single (index i) (1:ℝ),EuclideanSpace.single (index j) (1:ℝ)⟫ = _
  simp [EuclideanSpace.inner_single_left,PiLp.single_apply]
def joint (g : Fin t) : Space t l :=
  (axis (none : Axis t l) : Space t l) + ∑ j : Fin l, (axis (some (g,j)) : Space t l)
theorem center_dot (g : Fin t) :
    ⟪(axis (none : Axis t l) : Space t l),joint g⟫ = 1 := by
  simp [joint,inner_add_right,inner_sum,basis_inner]
theorem partner_dot (g h : Fin t) (j : Fin l) :
    ⟪(axis (some (h,j)) : Space t l),joint g⟫ = if h=g then 1 else 0 := by
  by_cases H : h=g
  · subst h
    simp [joint,inner_add_right,inner_sum,basis_inner]
  simp [joint,inner_add_right,inner_sum,basis_inner,H]
theorem joints (g h : Fin t) :
    ⟪joint g,(joint h:Space t l)⟫ = 1+if g=h then (l:ℝ) else 0 := by
  unfold joint at *
  rw [inner_add_left,sum_inner]
  change ⟪(axis (none : Axis t l) : Space t l),joint h⟫ +
    ∑ j : Fin l, ⟪(axis (some (g,j)) : Space t l),joint h⟫ = _
  by_cases H : g=h <;> simp [partner_dot,center_dot,H]
theorem norm_joint (g : Fin t) : ‖(joint g:Space t l)‖ = Real.sqrt (l+1) := by
  rw [← Real.sqrt_sq (norm_nonneg (joint g : Space t l)),← real_inner_self_eq_norm_sq,
    joints,if_pos rfl,add_comm]
def scale (l : ℕ) : ℝ := 1 / Real.sqrt (l+1)
theorem scale_pos (l : ℕ) : 0 < scale l := by unfold scale; positivity
theorem scale_lt (hl : 1 ≤ l) : scale l < 9/10 := by
  have ht : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hs : (10:ℝ)/9 < Real.sqrt ((l:ℝ)+1) :=
    (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  unfold scale
  rw [div_lt_iff₀ (by positivity)]
  linarith
def ray (g : Fin t) : Dir (Space t l) :=
  ⟨scale l • (joint g : Space t l), by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (scale_pos l),
      norm_joint,scale,div_mul_cancel₀ _ (by positivity)]⟩
def feature : Atom t l → Dir (Space t l)
  | .inl i => axis i
  | .inr g => ray g
def truth (t l : ℕ) : Dict (Space t l) (width t l) := feature ∘ pos.symm
scoped instance eventSpace (t l : ℕ) : MeasurableSpace (Event t l) := ⊤
scoped instance eventSingle (t l : ℕ) : MeasurableSingletonClass (Event t l) :=
  ⟨fun _ => trivial⟩
def a (t l : ℕ) : ℝ := 1/((2 : ℕ) : ℝ)^(width t l+3)
def b (t l : ℕ) : ℝ := 1/(4*(t:ℝ)^2*l)
def c (t l : ℕ) : ℝ :=
  (1 - a t l - t*b t l - t*l*(t-1:ℝ)*b t l)/t
def p : Event t l → ℝ
  | .inl (.inl none) => a t l
  | .inl (.inl (some _)) => (t-1:ℝ)*b t l
  | .inl (.inr _) => c t l
  | .inr _ => b t l
def distribution (t l : ℕ) := Table.law (p (t:=t) (l:=l))
def support : Event t l → Finset (Atom t l)
  | .inl i => {i}
  | .inr g => insert center (Finset.univ.image (partner g))
def datum (x : Event t l) : Space t l := ∑ i ∈ support x, (feature i : Space t l)
def law (t l : ℕ) := (distribution t l).map datum
def rate (i : Atom t l) : ℝ :=
  (distribution t l).real {x | i ∈ support x}
def pairRate (i j : Atom t l) : ℝ :=
  (distribution t l).real {x | i ∈ support x ∧ j ∈ support x}
def cond (i j : Atom t l) := pairRate i j / rate i
def supportNum (x : Event t l) := (support x).map pos.toEmbedding
end
end Rare

namespace Samples
section
open scoped Classical Sparse
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {lam : ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {A J : Finset (Dir E)} {N : ℕ}
variable [IsProbabilityMeasure μ] {B g η : ℝ} 
variable [FiniteDimensional ℝ E] [Nonempty (Dir E)] [NeZero m] {ε₀ ε : ℝ}
theorem certified_gap (hl : 0 < lam) (hm : Moment μ) (V : Dict E m) (hε : ε₀ < ε)
    (S : Scheme lam μ m) (ho : ∀ U, Optimal lam μ U → Recovers V U ε₀)
    {W : Dict E m} (hw : Optimal lam μ W) :
    ∃ g > (0 : ℝ), (g = 1 ∨ ∃ l, 1 ≤ l ∧ ∃ P ∈ S.D l, ∃ Q ∈ S.D l,
      g = S.costAt l P - 2*tau l - (S.costAt l Q + tau l)) ∧
      ∀ U, ¬ Recovers V U ε → objective lam μ W + g ≤ objective lam μ U := by sorry
end
end Samples

namespace Samples
section
open scoped Classical Sparse
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {lam : ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {A J : Finset (Dir E)} {N : ℕ}
variable [IsProbabilityMeasure μ] {B g η : ℝ} 
variable {n : ℕ} {ν : Measure (Ambient n)} [IsProbabilityMeasure ν]
theorem sample_recovery (hl : 0 < lam) (hm : Moment ν) (V W : Dict (Ambient n) m)
    (_hw : Optimal lam ν W) (ε : ℝ) (hg : 0 < g)
    (hgap : ∀ U, ¬ Recovers V U ε → objective lam ν W + g ≤ objective lam ν U)
    (he : 0 < η) (hee : η ≤ 1) (hb : 1 ≤ B)
    (ht : (∫ y, tail B y ∂ν) ≤ η*g/64) (hn : 0 < N)
    (hN : threshold B g (radius lam B g) η (n*m) ≤ N) :
    ∃ S : Set (Fin N → Ambient n), MeasurableSet S ∧ 1-η ≤ (draws ν N).real S ∧
      ∀ X ∈ S, (∀ U : Dict (Ambient n) m, |empirical lam X U - objective lam ν U| ≤ 21*g/64)
        ∧ (∀ U, Best lam X U → Recovers V U ε) := by sorry
end
end Samples

namespace Samples
section
open scoped Classical Sparse
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {lam : ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {A J : Finset (Dir E)} {N : ℕ}
theorem occupancy_exact [IsProbabilityMeasure μ] (hl : 0 < lam) (ha : ActiveRays lam μ A)
    (J : Finset (Dir E)) (N : ℕ) :
    (draws μ N).real {X | seen lam A X = J} = occupancy lam μ N J := by sorry
theorem hall_probability [IsProbabilityMeasure μ] [Nonempty (Dir E)]
    (hl : 0 < lam) (ha : ActiveRays lam μ A) (hm : A.card ≤ m) (hn : 0 < N)
    (V : Dict E m) (ε : ℝ) :
    (draws μ N).real {X | ∀ U, Best lam X U → Recovers V U ε} =
      ∑ J ∈ A.powerset with passes V ε J, occupancy lam μ N J := by sorry
end
end Samples

namespace Rare
section
open scoped Classical Sparse
variable {t l : ℕ}
open Samples
theorem original (ht : 2 ≤ t) (hl : 1 ≤ l) :
    noisy (Sparse.law (truth t l) ((distribution t l).map supportNum) (Measure.dirac 1)) 0 =
      law t l := by sorry
theorem support_count (x : Event t l) : (supportNum x).card ≤ l+1 := by sorry
theorem coherence (hl : 1 ≤ l) (i j : Atom t l) (hne : i ≠ j) :
    |⟪(feature i:Space t l),(feature j:Space t l)⟫| ≤ scale l := by sorry
theorem marginal_min (ht : 2 ≤ t) (hl : 1 ≤ l) (i : Atom t l) :
    1/(4*(width t l:ℝ)) ≤ rate i := by sorry
theorem cooccurrence (ht : 2 ≤ t) (hl : 1 ≤ l) :
    (∀ i j : Atom t l, i ≠ j → cond i j ≤ 1/(t:ℝ)) ∧
    (∃ i j : Atom t l, i ≠ j ∧ cond i j = 1/(t:ℝ)) := by sorry
theorem population {U : Dict (Space t l) (width t l)} (ht : 2 ≤ t) (hl : 1 ≤ l)
    (hu : Optimal (1/2) (law t l) U) :
    ∃ τ : Equiv.Perm (Fin (width t l)), ∀ j, U (τ j) = truth t l j := by sorry
theorem failure_mass (ht : 2 ≤ t) (hl : 1 ≤ l) (N : ℕ) :
    (draws (law t l) N).real {X | ∀ U, Best (1/2) X U → Recovers (truth t l) U (1/10)}
      ≤ 1-(1-a t l)^N := by sorry
theorem exponential (ht : 2 ≤ t) (hl : 1 ≤ l) {N : ℕ} {η : ℝ}
    (hs : 1 - η ≤ (draws (law t l) N).real
      {X | ∀ U, Best (1/2) X U → Recovers (truth t l) U (1/10)}) :
    (2^ (width t l+3) - (1:ℝ)) * Real.log (1/η) ≤ N := by sorry
end
end Rare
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
namespace Rank
section
open scoped Sparse
variable {n m : ℕ}
variable {U V : Dict (Ambient n) m} {x y z : Code m} {C : Fin m → Code m}
  {s h e a B γ : ℝ}
/-- The lower singular-value inequality on the original columns. -/
def RankAt (V : Dict (Ambient n) m) (s : ℝ) :=
  ∀ x : Code m, s * ‖(WithLp.toLp ((2 : ℕ) : ENNReal) x : Ambient m)‖ ≤ ‖fit V x‖
def ℓ₁ (z : Code m) := ∑ i, |z i|
def mul (C : Fin m → Code m) : Code m →ₗ[ℝ] Code m where
  toFun x := ∑ i, x i • C i
  map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum,mul_smul]
structure Columns (V U : Dict (Ambient n) m) (C : Fin m → Code m) (e h : ℝ) : Prop where
  pos : ∀ i, 0 ≤ C i
  small : ∀ i, mass (C i) ≤ h
  approx : ∀ i, ‖(V i:Ambient n)-fit U (C i)‖ ≤ e
end
end Rank
namespace Rank
section
open scoped Sparse
variable {n m : ℕ}
def coeff (m : ℕ) (h s : ℝ) := ((2 : ℕ) : ℝ)*Real.sqrt m*h/s
def mean (π : Measure (Finset (Fin m))) (ν : Measure ℝ) (i : Fin m) :=
  π.real {S | i ∈ S} * ∫ x, x ∂ν
def budget (π : Measure (Finset (Fin m))) (ν : Measure ℝ) := ∑ i, mean π ν i
def err (lam B γ a : ℝ) := ((2 : ℕ) : ℝ)*Real.sqrt (lam*B/γ)/a
def height (B γ a : ℝ) := ((2 : ℕ) : ℝ)*B/(a*γ)
def D0 (m : ℕ) (h s e A lam B : ℝ) :=
  coeff m h s * (e * A + Real.sqrt (((2 : ℕ) : ℝ)*lam*B))
def delta (m : ℕ) (h s e A lam B α : ℝ) :=
  (B-A+D0 m h s e A lam B+A*e)/α
def errCap (m : ℕ) (h s e A lam B α : ℝ) :=
  1-(1-e)/(1+delta m h s e A lam B α)
def inflated (n : ℕ) (A lam v g : ℝ) := A + (n*v/((2 : ℕ) : ℝ)+g)/lam
def resolution (m : ℕ) (s a γ α A lam B : ℝ) :=
  errCap m (height B γ a) s (err lam B γ a) A lam B α
end
end Rank
section
open Sparse
open scoped Sparse
variable {n m : ℕ} {v : ℝ≥0} {lam : ℝ} {μ : Measure (Ambient n)}
theorem comparison [IsProbabilityMeasure μ] (hm : Moment μ) (hl : 0 < lam)
    (U : Dict (Ambient n) m) (v : ℝ≥0) :
    objective lam μ U ≤ objective lam (noisy μ v) U ∧
    objective lam (noisy μ v) U ≤ objective lam μ U + n * (v:ℝ) / 2 := by sorry
end
namespace Sparse
section
open Sparse
open scoped Sparse
variable {n m : ℕ} {v : ℝ≥0} {lam : ℝ} {μ : Measure (Ambient n)}
variable {V U : Dict (Ambient n) m} {π : Measure (Finset (Fin m))} {ν : Measure ℝ}
    [IsProbabilityMeasure π] [IsProbabilityMeasure ν]
variable {a h ε c γ : ℝ} {i l : Fin m} {w : Ambient n}
theorem sufficient_recovery (hl : 0 < lam) (hν : Integrable (fun x => x^2) ν)
    (ha : lam ≤ a/4) (he : 0 < ε) (he' : ε < min (1/2) ((1-c)/4))
    (hs : ∀ i j, i ≠ j → |⟪(V i:Ambient n),(V j:Ambient n)⟫| ≤ c)
    (hg : ∀ i : Fin m, γ ≤ π.real {{i}} * ν.real (Ici a))
    (hb : excess lam (law V π ν) V + n*(v:ℝ)/2 < γ * lam * ε * a / 2)
    (hu : Optimal lam (noisy (law V π ν) v) U) : Recovers V U ε := by sorry
end
end Sparse
namespace Rank
section
open Sparse
open scoped Sparse
variable {n m : ℕ} {v : ℝ≥0} {lam : ℝ} {μ : Measure (Ambient n)}
variable {U V : Dict (Ambient n) m} {x y z : Code m} {C : Fin m → Code m} {s h e a B γ : ℝ}
variable {π : Measure (Finset (Fin m))} {ν : Measure ℝ} [IsProbabilityMeasure π] [IsProbabilityMeasure ν]
variable {α c g A : ℝ}
theorem invertible (H : Columns V U C e h) (Hrank : RankAt V s)
    (hs : 0 < s) (he : 0 ≤ e) (hsmall : Real.sqrt m * e ≤ s/2) :
    Function.Bijective (mul C) := by sorry
theorem inv_estimate (H : Columns V U C e h) (Hrank : RankAt V s)
    (hs : 0 < s) (he : 0 ≤ e) (hh : 0 ≤ h) (hsmall : Real.sqrt m * e ≤ s/2)
    (z : Code m) : |mass z| ≤ coeff m h s * ‖fit U z‖ := by sorry
omit [IsProbabilityMeasure π] [IsProbabilityMeasure ν] in
theorem mass_cap (H : Columns V U C e h) {α : ℝ} (ha : 0 < α)
    (hα : ∀ i, α ≤ mean π ν i)
    (hb : ∑ i, mean π ν i * mass (C i) ≤ B + D0 m h s e (budget π ν) lam B)
    (i : Fin m) :
    mass (C i) ≤ 1+delta m h s e (budget π ν) lam B α := by sorry
theorem full_rank (Hrank : RankAt V s)
    (hs : 0 < s) (hl : 0 < lam) (ha : 0 < a)
    (hν : Integrable (fun x => x^2) ν) (hpos : ∀ᵐ x ∂ν, 0 ≤ x)
    (hγ : 0 < γ) (hsolo : ∀ i : Fin m, γ ≤ π.real {{i}} * ν.real (Ici a))
    (ha' : 0 < α) (hα : ∀ i, α ≤ mean π ν i) (hA : 0 < budget π ν)
    (hg : 0 ≤ g)
    (hc : ∀ i j, i ≠ j → |⟪(V i:Ambient n),(V j:Ambient n)⟫| ≤ c)
    (hu : objective lam (noisy (law V π ν) v) U ≤
      objective lam (noisy (law V π ν) v) V + g) :
    let A := budget π ν; let B := inflated n A lam v g
    Real.sqrt m * err lam B γ a ≤ s/2 → err lam B γ a < 1 →
      resolution m s a γ α A lam B < (1-c)/4 →
        Recovers V U (resolution m s a γ α A lam B) := by sorry
theorem fixed_rate (m : ℕ) (hs : 0 < s) (ha : 0 < a) (hγ : 0 < γ) (hα : 0 < α)
    (hA : 0 < A) (hl : 0 ≤ lam) :
    resolution m s a γ α A lam A ≤
      (err 1 A γ a + delta m (height A γ a) s (err 1 A γ a) A 1 A α) * Real.sqrt lam := by sorry
theorem vanishing [NeZero m] (hr : RankAt V s) (hs : 0 < s)
    (ha : 0 < a) (hγ : 0 < γ) (hsolo : ∀ i : Fin m, γ ≤ π.real {{i}} * ν.real (Ici a))
    (hν : Integrable (fun x => x^2) ν) (hpos : ∀ᵐ x ∂ν, 0 ≤ x)
    {ι : Type*} {L : Filter ι} {p g : ι → ℝ} {w : ι → ℝ≥0}
    (hp : Tendsto p L (𝓝 0)) (hv : Tendsto (fun x => (w x:ℝ) / p x) L (𝓝 0))
    (hg : Tendsto (fun x => g x / p x) L (𝓝 0)) (hp' : ∀ᶠ x in L, 0 < p x)
    (hg' : ∀ᶠ x in L, 0 ≤ g x) :
    let A := budget π ν
    let B := fun x => inflated n A (p x) (w x) (g x)
    let ε := fun x => resolution m s a γ (γ*a) A (p x) (B x)
    Tendsto ε L (𝓝 0) ∧ ∀ᶠ x in L, ∀ U : Dict (Ambient n) m,
      objective (p x) (noisy (law V π ν) (w x)) U ≤
        objective (p x) (noisy (law V π ν) (w x)) V + g x → Recovers V U (ε x) := by sorry
end
end Rank
namespace Sparse
section
open Sparse
open scoped Sparse
variable {n m : ℕ} {v : ℝ≥0} {lam : ℝ} {μ : Measure (Ambient n)}
variable {V U : Dict (Ambient n) m} {π : Measure (Finset (Fin m))} {ν : Measure ℝ}
    [IsProbabilityMeasure π] [IsProbabilityMeasure ν]
variable {a h ε c γ : ℝ} {i l : Fin m} {w : Ambient n}
theorem sufficient_live_merge (hl : 0 < lam) (hν : Integrable (fun x => x^2) ν)
    (hil : i < l) (hbis : Bisector (V i) (V l) c w)
    (ha : 0 < a) (ha' : lam ≤ (2*a*c)/4) (he : 0 < ε)
    (he' : ε ≤ min (1/2) ((1-c)/2)) (hh : h ≤ c*ε/4)
    (T : Dict (Ambient n) m)
    (hb : excess lam (law V π ν) T + n*(v:ℝ)/2 <
      (π.real {{i,l}} * ν.real (Icc a (a*(1+h))) ^ 2) * (lam * (2*a*c) * ε^2/16))
    (hu : Optimal lam (noisy (law V π ν) v) U) :
    (∃ j, UsedOn lam (signal V) (joint π ν) (select {i,l} (Icc a (a*(1+h)))) U j ∧
      Live lam (noisy (law V π ν) v) U j ∧
      ‖(U j:Ambient n) - w‖ ≤ ε ∧ Merges (V i) (V l) (U j) ε ((1-c)/2)) ∧
      LiveMerge lam (noisy (law V π ν) v) V U ε ((1-c)/2) := by sorry
end
end Sparse
namespace Rank
section
open Sparse
open scoped Sparse
variable {m : ℕ} {lam : ℝ}
theorem bounded_inverse {n : ℕ} {U V : Dict (Ambient n) m} {C : Fin m → Code m}
    {e h s : ℝ} (H : Columns V U C e h) (Hrank : RankAt V s)
    (hs : 0 < s) (he : 0 ≤ e) (hh : 0 ≤ h) (hsmall : Real.sqrt m * e ≤ s/2)
    (z : Code m) : ℓ₁ z ≤ coeff m h s * ‖fit U z‖ := by sorry
end
end Rank
end Dictionary
