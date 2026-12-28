module
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic.Linarith

/-!
# The effect of presentation on approximation by finitely many strategies

This is the Chapter 7 scope of *Structural Competition in Computation*, second edition.
We keep the output topology fixed when discarding parameter values. Relative
openness selects the robust locus and the stable core. A single proper
semialgebraic presentation can attain both optimal menu costs on all compact tests.
The cubic and affine examples record two different phenomena, a discontinuity under
perturbation and a reversal of the preferred component under a change of gap.
The last result realizes a prescribed component cost at the final refinement.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
/-! ## From components to finite menus -/
namespace StructureCompetition
section
variable {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
/-- Every neighborhood maps to a neighborhood relative to the closed output set. -/
def IsOpenAtInTarget (f : P → X) (p : P) : Prop :=
  ∀ U ∈ nhds p, f '' U ∈ nhdsWithin (f p) (closure (Set.range f))
/-- Points of relative openness of the map. -/
def openLocus (f : P → X) : Set P :=
  { p | IsOpenAtInTarget f p }
/-- The interior of the pointwise open locus. -/
def robustLocus (f : P → X) : Set P :=
  interior (openLocus f)
/-- Restrict the domain to a subset while keeping the original closed output space. -/
def restrictToTarget (f : P → X) (U : Set P) (p : U) : closure (Set.range f) :=
  ⟨f p.1, subset_closure (Set.mem_range_self p.1)⟩
/-- One connected component of the robust locus, viewed in the original parameter space. -/
def componentSet (f : P → X) (c : ConnectedComponents (robustLocus f)) : Set P :=
  { p | ∃ hp : p ∈ robustLocus f, ConnectedComponents.mk ⟨p, hp⟩ = c }
/-- Relative openness at a point of the restricted domain, tested against the original closed image. -/
def IsOpenAtOnInTarget (f : P → X) (S : Set P) (p : P) : Prop :=
  p ∈ S ∧ ∀ U ∈ nhdsWithin p S, f '' U ∈ nhdsWithin (f p) (closure (Set.range f))
/-- Keep the relatively open points of the current restriction. -/
def glaeserStep (f : P → X) (S : Set P) : Set P :=
  { p | IsOpenAtOnInTarget f S p }
/-- Iterate the restriction from the entire parameter space. -/
def glaeserIter (f : P → X) : ℕ → Set P
  | 0 => Set.univ
  | i + 1 => glaeserStep f (glaeserIter f i)
/-- Union of all restrictions that are open maps to the original closed output space. -/
def stableCore (f : P → X) : Set P :=
  ⋃ (S : Set P) (_ : IsOpenMap (restrictToTarget f S)), S
/-- A connected component of the stable core viewed in the original space. -/
def stableComponentSet (f : P → X) (c : ConnectedComponents (stableCore f)) : Set P :=
  Subtype.val '' (ConnectedComponents.mk ⁻¹' {c})
end
section
variable {X : Type*} [PseudoMetricSpace X] {ι : Type*}
/-- Closed set of outputs attainable by one strategy. -/
def closedAttainable (S : ι → Set X) (h : ι) : Set X :=
  closure (S h)
/-- Closure of the union of all outputs. -/
def globalClosure (S : ι → Set X) : Set X :=
  closure (⋃ h, S h)
/-- Distance from the target point to the closed outputs of one strategy. -/
noncomputable def strategyErr (S : ι → Set X) (h : ι) (x : X) : ℝ :=
  Metric.infDist x (closedAttainable S h)
/-- Best pointwise error among the chosen strategies. -/
noncomputable def menuPointErr (S : ι → Set X) (T : Finset ι) (hT : T.Nonempty) (x : X) : ℝ :=
  T.inf' hT (fun h => strategyErr S h x)
/-- Worst pointwise error over the target set. -/
noncomputable def menuErr (S : ι → Set X) (K : Set X) (T : Finset ι) (hT : T.Nonempty) : ℝ :=
  sSup (menuPointErr S T hT '' K)
/-- Infimum of worst errors over nonempty menus of at most the prescribed size. -/
noncomputable def W (S : ι → Set X) (K : Set X) (j : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ (T : Finset ι) (hT : T.Nonempty), T.card ≤ j ∧ r = menuErr S K T hT }
/-- Worst distance to the closed union, allowing free choice of strategy. -/
noncomputable def W_inf (S : ι → Set X) (K : Set X) : ℝ :=
  sSup ((fun x => Metric.infDist x (globalClosure S)) '' K)
end
section
variable {P X : Type*} [TopologicalSpace P] [PseudoMetricSpace X]
/-- Finite-menu error with robust components as strategies. -/
noncomputable def W_R (f : P → X) (K : Set X) (j : ℕ) : ℝ :=
  W (fun c => f '' componentSet f c) K j
/-- Finite-menu error with stable components as strategies. -/
noncomputable def W_M (f : P → X) (K : Set X) (j : ℕ) : ℝ :=
  W (fun c => f '' stableComponentSet f c) K j
/-- Adaptive error using the robust components. -/
noncomputable def W_inf_R (f : P → X) (K : Set X) : ℝ :=
  W_inf (fun c => f '' componentSet f c) K
/-- Adaptive error using the stable components. -/
noncomputable def W_inf_M (f : P → X) (K : Set X) : ℝ :=
  W_inf (fun c => f '' stableComponentSet f c) K
/-- Worst distance to the closure of the original output set. -/
noncomputable def W_inf_target (f : P → X) (K : Set X) : ℝ :=
  sSup ((fun x => Metric.infDist x (closure (Set.range f))) '' K)
end
/-! ## Arbitrary real norms -/
/-- A real norm specified by its function, subadditivity, homogeneity and definiteness. -/
structure RealNorm (X : Type*) [AddCommGroup X] [Module ℝ X] where
  toFun : X → ℝ
  map_add_le' : ∀ x y : X, toFun (x + y) ≤ toFun x + toFun y
  map_smul' : ∀ (c : ℝ) (x : X), toFun (c • x) = |c| * toFun x
  eq_zero_of_map_eq_zero' : ∀ x : X, toFun x = 0 → x = 0
namespace RealNorm
variable {X : Type*} [AddCommGroup X] [Module ℝ X]
instance : CoeFun (RealNorm X) (fun _ => X → ℝ) := ⟨RealNorm.toFun⟩
lemma map_zero (N : RealNorm X) : N 0 = 0 := by
  have h := N.map_smul' 0 0
  simp at h
  exact h
lemma map_neg (N : RealNorm X) (x : X) : N (-x) = N x := by
  have h := N.map_smul' (-1) x
  simp at h
  exact h
lemma nonneg (N : RealNorm X) (x : X) : 0 ≤ N x := by
  have h : N (x + (-x)) ≤ N x + N (-x) := N.map_add_le' x (-x)
  rw [add_neg_cancel, N.map_zero, N.map_neg] at h
  linarith
end RealNorm
/-- The same real vector space endowed with the chosen norm. -/
def WithNorm {X : Type*} [AddCommGroup X] [Module ℝ X] (_N : RealNorm X) : Type _ := X
namespace WithNorm
variable {X : Type*} [AddCommGroup X] [Module ℝ X] (N : RealNorm X)
/-- Identity equivalence into the renormed space. -/
def ofX : X ≃ WithNorm N := Equiv.refl X
/-- Identity equivalence back to the original space. -/
def toX : WithNorm N ≃ X := Equiv.refl X
instance : AddCommGroup (WithNorm N) := inferInstanceAs (AddCommGroup X)
instance : Module ℝ (WithNorm N) := inferInstanceAs (Module ℝ X)
instance : Norm (WithNorm N) := ⟨fun x => N (toX N x)⟩
theorem core : NormedSpace.Core ℝ (WithNorm N) where
  norm_nonneg x := N.nonneg (toX N x)
  norm_eq_zero_iff x := ⟨N.eq_zero_of_map_eq_zero' (toX N x), fun h => h ▸ N.map_zero⟩
  norm_smul c x := by
    change N (c • toX N x) = |c| * N (toX N x)
    exact N.map_smul' c (toX N x)
  norm_triangle x y := N.map_add_le' (toX N x) (toX N y)
noncomputable instance : NormedAddCommGroup (WithNorm N) :=
  NormedAddCommGroup.ofCore (core N)
noncomputable instance : NormedSpace ℝ (WithNorm N) :=
  NormedSpace.ofCore (core N)
/-- Budgeted error on the unit sphere for the chosen norm. -/
noncomputable def W_norm {ι : Type*} (B : ι → Set X) (j : ℕ) : ℝ :=
  W (fun h => ofX N '' B h) (Metric.sphere (0 : WithNorm N) 1) j
/-- Adaptive error on the unit sphere for the chosen norm. -/
noncomputable def W_inf_norm {ι : Type*} (B : ι → Set X) : ℝ :=
  W_inf (fun h => ofX N '' B h) (Metric.sphere (0 : WithNorm N) 1)
end WithNorm
end StructureCompetition
/-! ## Semialgebraic presentations -/
namespace StructureCompetition.RealProjection
open Set Filter Topology
/-- Two real values have identical strict positive and negative tests. -/
def SameSign (a b : ℝ) := (0 < a ↔ 0 < b) ∧ (a < 0 ↔ b < 0)
section
variable {R : Type*} [CommRing R]
/-- The ring morphisms give the same sign for each member of the finite test set. -/
def Agrees (S : Finset R) (x y : R →+* ℝ) :=
  ∀ r ∈ S, SameSign (x r) (y r)
end
variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
/-- Polynomial functions generated by constants and real linear forms under sums and products. -/
inductive IsPoly : (E → ℝ) → Prop
  | const (c : ℝ) : IsPoly (fun _ => c)
  | linear (f : E →ₗ[ℝ] ℝ) : IsPoly f
  | add {f g : E → ℝ} (hf : IsPoly f) (hg : IsPoly g) : IsPoly (fun x => f x + g x)
  | mul {f g : E → ℝ} (hf : IsPoly f) (hg : IsPoly g) : IsPoly (fun x => f x * g x)
/-- The subalgebra of polynomial functions. -/
def polynomials (E : Type*) [AddCommGroup E] [Module ℝ E] : Subalgebra ℝ (E → ℝ) where
  carrier := {f | IsPoly f}
  add_mem' hf hg := IsPoly.add hf hg
  mul_mem' hf hg := IsPoly.mul hf hg
  zero_mem' := IsPoly.const 0
  one_mem' := IsPoly.const 1
  algebraMap_mem' c := IsPoly.const c
/-- The underlying ring of polynomial functions. -/
abbrev PolyRing (E : Type*) [AddCommGroup E] [Module ℝ E] := ↥(polynomials E)
/-- Evaluation of a polynomial function at a point. -/
def point (x : E) : PolyRing E →+* ℝ where
  toFun f := f.val x
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
/-- A predicate determined by the signs of finitely many polynomial functions. -/
def Semi (P : E → Prop) := ∃ S : Finset (PolyRing E),
  ∀ x y, Agrees S (point x) (point y) → (P x ↔ P y)
end StructureCompetition.RealProjection
namespace StructureCompetition.SemiGeometry
open RealProjection Set Topology
/-- Finite-dimensional real coordinate space with its product topology. -/
abbrev Model (n : ℕ) := Fin n → ℝ
section
variable {E F P : Type*}
/-- Graph of the output map with the source embedded in coordinates, output first. -/
def Diagram {P E F : Type*} (e : P → E) (f : P → F) : Set (F × E) :=
  Set.range (fun p => (f p,e p))
variable {Q : Type*}
/-- Continuous surjection having a semialgebraic diagram in some embedded coordinate model. -/
def Presents {P Q E : Type*} [TopologicalSpace Q] [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : P → E) (q : Q → P) :=
  Continuous q ∧ Function.Surjective q ∧ ∃ (n : ℕ) (a : Q → Model n),
    IsEmbedding a ∧ Semi (fun z => z ∈ Diagram a (e ∘ q))
end
universe u
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {P : Type u} [TopologicalSpace P]
/-- Robust-menu errors for all semialgebraic presentations of the specified source. -/
def robustCosts (e : P → E) (f : P → F) (K : Set F) (j : ℕ) : Set ℝ :=
  {r | ∃ (Q : Type u) (_ : TopologicalSpace Q) (q : Q → P),
    Presents e q ∧ W_R (f ∘ q) K j = r}
/-- Stable-menu errors over the same class of presentations. -/
def stableCosts (e : P → E) (f : P → F) (K : Set F) (j : ℕ) : Set ℝ :=
  {r | ∃ (Q : Type u) (_ : TopologicalSpace Q) (q : Q → P),
    Presents e q ∧ W_M (f ∘ q) K j = r}
end StructureCompetition.SemiGeometry
/-! ## The semialgebraic open locus and finite stabilization -/
namespace StructureCompetition.SemiGeometry
open RealProjection Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {P : Type*} [TopologicalSpace P] {e : P → E} {f : P → F}
/-- A linear image in the indicated number of coordinates has nonempty interior. -/
def ShowsDim (S : Set E) (k : ℕ) :=
  ∃ g : E →ₗ[ℝ] Model k, (interior (g '' S)).Nonempty
/-- Supremum of the dimensions detected by linear images with nonempty interior. -/
def dimension (S : Set E) := sSup {n | ShowsDim S n}
section
variable (he : IsEmbedding e) (hf : Continuous f) (h : Semi (fun z => z ∈ Diagram e f)) [Nonempty P]
include he hf h
/-- The finitely many robust components are open and path connected, and their closed outputs cover the target. -/
theorem attainability :
    Finite (ConnectedComponents (robustLocus f)) ∧
    Nonempty (ConnectedComponents (robustLocus f)) ∧
    (∀ c, (componentSet f c).Nonempty ∧ IsOpen (componentSet f c) ∧
      IsPathConnected (componentSet f c)) ∧
    closure (⋃ c, f '' componentSet f c) = closure (Set.range f) ∧
    (⋃ c, closure (f '' componentSet f c)) = closure (Set.range f) := by sorry
end
variable (he : IsEmbedding e) (h : Semi (fun z => z ∈ Diagram e f))
include he h
/-- At the dimension of the closed output set the refinement is stationary and equals the stable core. -/
theorem stabilization :
    glaeserIter f (dimension (closure (Set.range f)) + 1) =
      glaeserIter f (dimension (closure (Set.range f))) ∧
    stableCore f = glaeserIter f (dimension (closure (Set.range f))) := by sorry
end StructureCompetition.SemiGeometry
/-! ## Proper presentations and simultaneous minimization -/
namespace StructureCompetition.Intrinsic
open Set Filter Topology RealProjection SemiGeometry
open scoped unitInterval
/-- A family of continuous nonnegative height constraints, with each function h bounded above by one. -/
structure HeightRule (P ι : Type*) [TopologicalSpace P] where
  r : ι → P → ℝ
  h : ι → P → ℝ
  cr : ∀ i, Continuous (r i)
  ch : ∀ i, Continuous (h i)
  nr : ∀ i x, 0 ≤ r i x
  nh : ∀ i x, 0 ≤ h i x
  cap : ∀ i x, h i x ≤ 1
namespace HeightRule
variable {P ι : Type*} [TopologicalSpace P] (c : HeightRule P ι) (k : ℕ)
/-- Base points where vanishing numerators force the corresponding denominator to vanish. -/
def domain : Set P := {x | ∀ i, c.r i x = 0 → c.h i x = 0}
/-- Points above the base satisfying every height constraint with exponent k. -/
def space : Set (P × I) := {z | ∀ i, (z.2 : ℝ) * c.h i z.1 ^ k ≤ c.r i z.1}
/-- Projection of a lifted point to its base point. -/
def project (z : c.space k) := z.val.1
/-- The second coordinate of the lift. -/
def height (z : c.space k) : ℝ := z.val.2.val
/-- The zero section of the projection. -/
def base (x : P) : c.space k :=
  ⟨(x,0),fun i => by simpa using c.nr i x⟩
/-- The strictly positive part of the lift. -/
def positive : Set (c.space k) := {z | 0 < c.height k z}
theorem continuous_project : Continuous (c.project k) :=
  continuous_fst.comp continuous_subtypeVal
theorem continuous_base : Continuous (c.base k) :=
  (continuous_id.prodMk continuous_const).subtype_mk _
/-- Continuous retraction of each fiber to height zero. -/
def retract : C(c.space k,c.space k) :=
  ⟨c.base k ∘ c.project k,(c.continuous_base k).comp (c.continuous_project k)⟩
/-- Domain points satisfying the unit-height inequalities for the constraints active at x. -/
def testSet (x : P) := {u ∈ c.domain | ∀ i, c.r i x = 0 → c.h i u ^ k ≤ c.r i u}
variable {Y : Type*} [TopologicalSpace Y]
/-- At each domain point the active tests still map neighborhoods onto neighborhoods relative to the target. -/
def Lifts (f : P → Y) (L : Set Y) :=
  ∀ x ∈ c.domain, ∀ U ∈ 𝓝 x, f '' (U ∩ c.testSet k x) ∈ 𝓝[L] (f x)
end HeightRule
namespace Contact
variable {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
/-- The subset corresponding to a component of the subspace. -/
def part (M : Set P) (b : ConnectedComponents M) :=
  Subtype.val '' (ConnectedComponents.mk ⁻¹' {b} : Set M)
/-- A bijection on connected components with exact equality of each projected part. -/
def Matches (q : Q → P) (A : Set Q) (M : Set P) :=
  ∃ b : ConnectedComponents A ≃ ConnectedComponents M,
    ∀ j, q '' part A j = part M (b j)
end Contact
namespace Contact
variable {X P Q : Type} [PseudoMetricSpace X] [TopologicalSpace P] [TopologicalSpace Q]
/-- All robust and stable menu errors upstairs agree with the stable errors downstairs, including adaptive errors. -/
def Simultaneous (q : Q → P) (f : P → X) :=
  ∀ K : Set X, (∀ j, W_R (f ∘ q) K j = W_M f K j) ∧
    (∀ j, W_M (f ∘ q) K j = W_M f K j) ∧
    W_inf_R (f ∘ q) K = W_inf_M f K ∧ W_inf_M (f ∘ q) K = W_inf_M f K
end Contact
section
variable {P ι : Type} [TopologicalSpace P] {E Y : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {e : P → E} {f : P → Y}
/-- A proper presentation with interval fibers, a fiberwise collapse, a relatively open positive layer and exact component matching. -/
structure Realizes (e : P → E) (f : P → Y) (M : Set P) (L : Set Y)
    (c : HeightRule P ι) (k : ℕ) : Prop where
  exponent : 0 < k
  domain : c.domain = M
  closed : IsClosed (c.space k)
  presentation : Presents e (c.project k)
  proper : IsProperMap (c.project k)
  section_continuous : Continuous (c.base k)
  section_id : c.project k ∘ c.base k = id
  connected : ∀ x, IsConnected ((c.project k) ⁻¹' {x})
  intervals : ∀ x, ∃ b ∈ Icc (0:ℝ) 1, c.height k '' ((c.project k) ⁻¹' {x}) = Icc 0 b
  collapse : Nonempty ((ContinuousMap.id (c.space k)).HomotopyWith (c.retract k)
    (fun u => (∀ z, c.project k (u z) = c.project k z) ∧ ∀ x, u (c.base k x) = c.base k x))
  positive : IsOpen (c.positive k)
  image : c.project k '' c.positive k = M
  active : c.Lifts k f L
  open_output : ∀ z ∈ c.positive k, ∀ U ∈ 𝓝 z,
    (f ∘ c.project k) '' (U ∩ c.positive k) ∈ 𝓝[L] (f (c.project k z))
  components : ∀ A : Set (c.space k), c.positive k ⊆ A → A ⊆ c.project k ⁻¹' M →
    Contact.Matches (c.project k) A M
/-- Realization of the stable core with exact robust and stable loci, component projections and costs. -/
structure AttainsProper (e : P → E) (f : P → Y) (c : HeightRule P ι) (k : ℕ) : Prop where
  model : Realizes e f (stableCore f) (closure (range f)) c k
  robust : robustLocus (f ∘ c.project k) = c.positive k ∪ c.base k '' robustLocus f
  core : stableCore (f ∘ c.project k) = c.project k ⁻¹' stableCore f
  image : c.project k '' robustLocus (f ∘ c.project k) = stableCore f
  robust_parts : Contact.Matches (c.project k) (robustLocus (f ∘ c.project k)) (stableCore f)
  stable_parts : Contact.Matches (c.project k) (stableCore (f ∘ c.project k)) (stableCore f)
  all_menus : Contact.Simultaneous (c.project k) f
/-- Both menu minima hold on every compact nonempty test, with an equivalent presentation-independent criterion for strict advantage. -/
def Minimizes (e : P → E) (f : P → Y) {Q : Type} [TopologicalSpace Q] (q : Q → P) :=
  ∀ K : Set Y, IsCompact K → K.Nonempty → ∀ j ≥ 1,
    IsLeast (robustCosts e f K j) (W_R (f ∘ q) K j) ∧
    IsLeast (stableCosts e f K j) (W_M (f ∘ q) K j) ∧
    (W_inf_target f K < W_M f K j ↔
      ∀ (D : Type) [TopologicalSpace D] (p : D → P), Presents e p →
        W_inf_R (f ∘ p) K < W_R (f ∘ p) K j)
/-- One height rule works for all sufficiently large exponents and all tests and budgets at once. -/
theorem proper_simultaneous_minimum (he : IsEmbedding e)
    (hg : Semi (fun z => z ∈ Diagram e f)) (hc : Continuous f) :
    ∃ (ι : Type) (_ : Finite ι) (c : HeightRule P ι) (N : ℕ), 0 < N ∧
      ∀ k ≥ N, AttainsProper e f c k ∧ Minimizes e f (c.project k) := by sorry
end
namespace Presentations
variable {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] {q : Q → P}
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {e : P → E} {g : P → Y}
/-- A presentation with connected fibers, a proper presentation or a covering map. -/
def EquivalentPresentation (q : Q → P) :=
  (∀ p, IsConnected (q ⁻¹' {p})) ∨ IsProperMap q ∨ IsCoveringMap q
/-- The loci pull back under an open presentation, and the indicated additional hypotheses preserve the menu costs. -/
theorem open_presentation [Nonempty P] (he : IsEmbedding e)
    (hg : Semi (fun z => z ∈ Diagram e g)) (hc : Continuous g)
    (hq : Presents e q) (ho : IsOpenMap q) :
    openLocus (g ∘ q) = q ⁻¹' openLocus g ∧
    robustLocus (g ∘ q) = q ⁻¹' robustLocus g ∧
    (∀ i, glaeserIter (g ∘ q) i = q ⁻¹' glaeserIter g i) ∧
    stableCore (g ∘ q) = q ⁻¹' stableCore g ∧
    ∀ K : Set Y, IsCompact K → K.Nonempty →
      (∀ j ≥ 1, W_R g K j ≤ W_R (g ∘ q) K j) ∧ W_inf_R (g ∘ q) K = W_inf_R g K ∧
      (EquivalentPresentation q →
        range (fun a => closure ((g ∘ q) '' componentSet (g ∘ q) a)) =
          range (fun b => closure (g '' componentSet g b)) ∧
        ∀ j ≥ 1, W_R (g ∘ q) K j = W_R g K j) ∧
      ((∀ p, IsConnected (q ⁻¹' {p})) ∨ IsProperMap q →
        ∀ j ≥ 1, W_M (g ∘ q) K j = W_M g K j) := by sorry
end Presentations
/-! ## The homotopy information and a prescribed closed target -/
namespace Geometric
section
variable {X Y E F : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- Include the homotopy time coordinate in the embedding. -/
def clock (e : X → E) (z : I × X) := ((z.1:ℝ),e z.2)
/-- A continuous map with semialgebraic graph in the given coordinates. -/
structure Trace (e : X → E) (a : Y → F) (g : X → Y) : Prop where
  cont : Continuous g
  graph : Semi (fun z : E × F => ∃ x, e x = z.1 ∧ a (g x) = z.2)
/-- A continuous semialgebraic homotopy with specified endpoints. -/
def Motion (e : X → E) (a : Y → F) (f g : X → Y) :=
  ∃ H : I × X → Y, Trace (clock e) a H ∧ (∀ x, H (0,x) = f x) ∧ ∀ x, H (1,x) = g x
/-- A semialgebraic homotopy equivalence with the specified forward map. -/
def Equivalence (e : X → E) (a : Y → F) (q : X → Y) :=
  Trace e a q ∧ ∃ g : Y → X, Trace a e g ∧
    Motion e e id (g ∘ q) ∧ Motion a a id (q ∘ g)
end
variable {P E : Type} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type} {c : HeightRule P ι} {k : ℕ} {e : P → E} {M R : Set P} {A : Set (c.space k)}
/-- Coordinates of the selected base locus. -/
def downstairs (e : P → E) (M : Set P) (x : M) := e x.val
/-- Coordinates of the selected lifted locus with the height retained. -/
def upstairs (e : P → E) (c : HeightRule P ι) (k : ℕ) (A : Set (c.space k)) (z : A) :=
  (e (c.project k z.val),c.height k z.val)
/-- A semialgebraic region with prescribed positive part and marked zero section. -/
structure Region (e : P → E) (c : HeightRule P ι) (k : ℕ)
    (M R : Set P) (A : Set (c.space k)) : Prop where
  embed : IsEmbedding e
  lower : Semi (fun x => x ∈ range (downstairs e M))
  upper : Semi (fun z => z ∈ range (upstairs e c k A))
  criterion : ∀ z, z ∈ A ↔ c.project k z ∈ M ∧
    (0 < c.height k z ∨ c.project k z ∈ R)
namespace Region
/-- The projection restricted to the indicated region and base locus. -/
def project (w : Region e c k M R A) (z : A) : M := ⟨c.project k z.val,((w.criterion _).mp z.property).1⟩
end Region
end Geometric
namespace Relative
section
variable {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y]
/-- Openness of the restriction relative to the given output set. -/
def OpenRestriction (f : P → Y) (L : Set Y) (M : Set P) :=
  ∀ x ∈ M, ∀ U ∈ 𝓝 x, f '' (U ∩ M) ∈ 𝓝[L] (f x)
/-- Parameters where the full map is open relative to the given output set. -/
def OpenAt (f : P → Y) (L : Set Y) :=
  {x | ∀ U ∈ 𝓝 x, f '' U ∈ 𝓝[L] (f x)}
/-- Interior of the pointwise open locus relative to the given output set. -/
def Robust (f : P → Y) (L : Set Y) := interior (OpenAt f L)
/-- Largest by inclusion among domains of relatively open restrictions. -/
def Largest (f : P → Y) (L : Set Y) (M : Set P) :=
  OpenRestriction f L M ∧ ∀ S, OpenRestriction f L S → S ⊆ M
end
open Contact
variable {P Q Y : Type} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace Y]
/-- A bijection of components preserving the entire projected parts and their outputs. -/
def ExactOutputs (q : Q → P) (f : P → Y) (A : Set Q) (M : Set P) :=
  ∃ b : ConnectedComponents A ≃ ConnectedComponents M, ∀ i,
    q '' part A i = part M (b i) ∧ (f ∘ q) '' part A i = f '' part M (b i)
end Relative
open Geometric
variable {P ι : Type} [TopologicalSpace P] {E Y : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
/-- A semialgebraic homotopy equivalence induced by the projection on a specified layer. -/
def EquivOver (e : P → E) (c : HeightRule P ι) (k : ℕ) (M R : Set P)
    (A : Set (c.space k)) :=
  ∃ w : Region e c k M R A,
    Geometric.Equivalence (upstairs e c k A) (downstairs e M) w.project
/-- A simultaneous minimizer with homotopy equivalences on the positive, robust and stable parts. -/
structure FullModel (e : P → E) (f : P → Y) (c : HeightRule P ι) (k : ℕ) : Prop where
  minimum : AttainsProper e f c k
  least : Minimizes e f (c.project k)
  positive : EquivOver e c k (stableCore f) ∅ (c.positive k)
  robust : EquivOver e c k (stableCore f) (robustLocus f) (robustLocus (f ∘ c.project k))
  stable : EquivOver e c k (stableCore f) (stableCore f) (stableCore (f ∘ c.project k))
namespace Relative
/-- The proper realization over an independent target, with exact images and matched component outputs. -/
structure FixedModel (e : P → E) (f : P → Y) (L : Set Y) (M : Set P)
    (c : HeightRule P ι) (k : ℕ) : Prop where
  realizes : Realizes e f M L c k
  original : Largest f L M
  lifted : Largest (f ∘ c.project k) L (c.project k ⁻¹' M)
  locus : Robust (f ∘ c.project k) L = c.positive k ∪ c.base k '' Robust f L
  robust_image : c.project k '' Robust (f ∘ c.project k) L = M
  largest_image : c.project k '' (c.project k ⁻¹' M) = M
  positive_parts : ExactOutputs (c.project k) f (c.positive k) M
  robust_parts : ExactOutputs (c.project k) f (Robust (f ∘ c.project k) L) M
  largest_parts : ExactOutputs (c.project k) f (c.project k ⁻¹' M) M
/-- The fixed-target realization with all three restricted projection equivalences. -/
structure FixedHomotopy (e : P → E) (f : P → Y) (L : Set Y) (M : Set P)
    (c : HeightRule P ι) (k : ℕ) : Prop where
  model : FixedModel e f L M c k
  positive : EquivOver e c k M ∅ (c.positive k)
  robust : EquivOver e c k M (Robust f L) (Robust (f ∘ c.project k) L)
  largest : EquivOver e c k M M (c.project k ⁻¹' M)
end Relative
end StructureCompetition.Intrinsic
namespace StructureCompetition.Triangulation
open Set Topology RealProjection SemiGeometry Intrinsic Intrinsic.Relative
variable {P E Y : Type} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [FiniteDimensional ℝ Y] {e : P → E} {f : P → Y} {L : Set Y}
/-- The proper height presentation can also realize all three homotopy equivalences simultaneously. -/
theorem proper_minimum_and_homotopies (he : IsEmbedding e)
    (hg : Semi (fun z => z ∈ Diagram e f)) (hc : Continuous f) :
    ∃ (ι : Type) (_ : Finite ι) (c : HeightRule P ι) (N : ℕ), 0 < N ∧
      ∀ k ≥ N, FullModel e f c k := by sorry
/-- For a closed semialgebraic target containing the image, the largest open restriction is definable and admits the stated proper lift. -/
theorem proper_fixed_target (he : IsEmbedding e)
    (hg : Semi (fun z => z ∈ Diagram e f)) (hc : Continuous f)
    (ht : Semi (fun y => y ∈ L)) (hL : IsClosed L) (hf : MapsTo f univ L) :
    ∃ M : Set P, Largest f L M ∧ Semi (fun x => x ∈ e '' M) ∧
      ∃ (ι : Type) (_ : Finite ι) (c : Intrinsic.HeightRule P ι) (N : ℕ), 0 < N ∧
        ∀ k ≥ N, FixedHomotopy e f L M c k := by sorry
/-- The lift realizes any restriction satisfying the largest-domain characterization. -/
theorem proper_largest {M : Set P} (he : IsEmbedding e)
    (hg : Semi (fun z => z ∈ Diagram e f)) (hc : Continuous f)
    (ht : Semi (fun y => y ∈ L)) (hL : IsClosed L) (hf : MapsTo f univ L) (h : Largest f L M) :
    ∃ (ι : Type) (_ : Finite ι) (c : Intrinsic.HeightRule P ι) (N : ℕ), 0 < N ∧
      ∀ k ≥ N, FixedHomotopy e f L M c k := by sorry
end StructureCompetition.Triangulation
/-! ## All norms and a cubic perturbation -/
namespace StructureCompetition
open Set Filter Topology
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [Nontrivial X]
/-- For finitely many closed cones, strict adaptive advantage for every norm is equivalent to total coverage with no sufficiently small subcover. -/
theorem theorem3_norm_robust_strict_advantage {ι : Type*} [Finite ι] [Nonempty ι]
    (B : ι → Set X)
    (hB_closed : ∀ h, IsClosed (B h))
    (hB_zero : ∀ h, (0 : X) ∈ B h)
    (hB_cone : ∀ h (t : ℝ), 0 ≤ t → ∀ x ∈ B h, t • x ∈ B h)
    {j : ℕ} (hj : 1 ≤ j) :
    (∀ N : RealNorm X, WithNorm.W_inf_norm N B < WithNorm.W_norm N B j) ↔
      (⋃ h, B h) = Set.univ ∧
        ∀ T : Finset ι, T.Nonempty → T.card ≤ j → (⋃ h ∈ T, B h) ≠ Set.univ := by sorry
/-- For a positive parameter below one, a single component has a positive error on the two-point test while two suffice. -/
theorem cubic_actual_stable_two {a:ℝ} (ha0:0<a) (ha1:a<1) :
    let f : ℝ→ℝ := fun t=>t^3-a*t
    let r:=Real.sqrt (a/3)
    let K:Set ℝ:={-1,1}
    stableCore f=robustLocus f ∧ W_M f K 1=W_R f K 1 ∧ W_M f K 1=1-2*r^3 ∧
      W_M f K 2=0 ∧ W_R f K 2=0 ∧ W_inf_M f K=0 ∧ W_inf_R f K=0 := by sorry
/-- At parameter zero every positive budget suffices on every nonempty compact target. -/
theorem cubic_zero_stable_error {K:Set ℝ}(hK:IsCompact K)(hne:K.Nonempty){j:ℕ}(hj:1≤j) :
    let f:ℝ→ℝ:=fun t=>t^3
    stableCore f=robustLocus f ∧ W_R f K j=0 ∧ W_M f K j=0 ∧ W_inf_R f K=0 ∧ W_inf_M f K=0 := by sorry
/-- The positive-side limit of the one-component stable error equals one. -/
theorem cubic_stable_jump_limit :
    Tendsto (fun a:ℝ=>W_M (fun t:ℝ=>t^3-a*t) ({-1,1}:Set ℝ) 1) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by sorry
/-- A continuous surjection collapsing the interval from minus one to one and translating the outer rays. -/
noncomputable def deadzoneMap (t : ℝ) : ℝ :=
  if 1 ≤ t then t - 1 else if t ≤ -1 then t + 1 else 0
end StructureCompetition
/-! ## The same affine programs under two presentations -/
namespace SignBudget
open Set Polynomial
/-- Univariate real polynomials. -/
abbrev Poly := ℝ[X]
/-- A real linear space of available polynomials. -/
abbrev Pool := Submodule ℝ Poly
/-- Insert one product into the current linear span. -/
def step (S : Pool) (f g : Poly) : Pool := S ⊔ Submodule.span ℝ {f * g}
/-- Starting with affine polynomials, each paid step multiplies two available members and enlarges the span. -/
inductive Built : ℕ → Pool → Prop where
  | start : Built 0 (degreeLE ℝ 1)
  | gate {m : ℕ} {S : Pool} {f g : Poly} :
      Built m S → f ∈ S → g ∈ S → Built (m+1) (step S f g)
/-- The polynomial lies in a span reachable with the stated number of products. -/
def Feasible (m : ℕ) (p : Poly) : Prop := ∃ S, Built m S ∧ p ∈ S
/-- Uniform error at most ε against the two signs on the positive and negative bands. -/
def Fits (p : Poly) (δ ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ x ∈ Icc δ 1, |p.eval x - 1| ≤ ε ∧ |p.eval (-x) + 1| ≤ ε
/-- All attainable upper bounds at the given multiplication budget and gap. -/
def errors (m : ℕ) (δ : ℝ) : Set ℝ := {ε | ∃ p, Feasible m p ∧ Fits p δ ε}
/-- Infimum of the certified uniform error bounds. -/
def E (m : ℕ) (δ : ℝ) := sInf (errors m δ)
end SignBudget
namespace BookSeven
open Set Polynomial SignBudget StructureCompetition
/-- The two weights of an affine program, intercept first. -/
abbrev Weights := Fin 2 → ℝ
/-- The zero-product readout, expanded from the two slots of the original compiler.
The full interval starts at zero, and both coordinate signs are evaluated. -/
def affine (z : Weights) : Poly :=
  ∑ i ∈ Finset.range 2, C (if h : 2*0+i < 2 then z ⟨_,h⟩ else 0) *
    (if i = 0 then 1 else X)
/-- Continuous pairs of function values over the positive band with the uniform norm. -/
abbrev Trace (a : ℝ) := C(Icc a 1, ℝ × ℝ)
/-- Pair of polynomial values at a point and its negative. -/
def view (a : ℝ) (p : Poly) : Trace a :=
  ⟨fun x => (p.eval x.val, p.eval (-x.val)),
    (p.continuous.comp continuous_subtypeVal).prodMk
      (p.continuous.comp continuous_subtypeVal.neg)⟩
/-- The constant target pair of opposite signs. -/
def goal (a : ℝ) : Trace a := ContinuousMap.const _ (1, -1)
/-- Trace of the affine polynomial on both bands. -/
def output (a : ℝ) (z : Weights) := view a (affine z)
/-- Finite-dimensional span of the target, constant trace and linear trace. -/
def ambient : Submodule ℝ (Trace 0) :=
  Submodule.span ℝ (insert (goal 0) ((fun i : ℕ => view 0 (X^i)) '' Iic 1))
/-- The monomials one and X in the trace span. -/
def atom (i : Fin 2) : ambient :=
  ⟨view 0 (X^i.val), Submodule.subset_span (Or.inr ⟨i.val, Nat.le_of_lt_succ i.isLt, rfl⟩)⟩
/-- The full trace in the span, prior to the selection of a gap. -/
def finiteOutput (z : Weights) : ambient :=
  ∑ i : Fin 2, (affine z).coeff i.val • atom i
variable {Q : Type*} [TopologicalSpace Q]
/-- A robust component of the full trace map. -/
abbrev Branch (q : Q → Weights) := ConnectedComponents (robustLocus (finiteOutput ∘ q))
/-- All weight vectors supplied by the selected component. -/
def branchWeights (q : Q → Weights) (c : Branch q) : Set Weights :=
  q '' componentSet (finiteOutput ∘ q) c
/-- Infimum of the uniform error on one gap using the indicated weights. -/
def value (A : Set Weights) (δ : ℝ) := Metric.infDist (goal δ) (output δ '' A)
/-- Error budgets achieved at all specified gaps with one fixed weight vector. -/
def fixedBounds (D : Set ℝ) (A : Set Weights) : Set ℝ :=
  {r | ∃ z ∈ A, ∀ δ ∈ D, Fits (affine z) δ r}
/-- The intercept and slope slots. -/
def pair (b a : ℝ) : Weights := ![b,a]
/-- Change of parameters inserting a flat interval at slope four thirds. -/
def artificial (p : ℝ × ℝ) : Weights := pair p.1 (4/3 + deadzoneMap p.2)
/-- Optimal error for the left component as a function of gap. -/
def leftCurve (δ:ℝ) : ℝ := if δ≤1/2 then 1-4*δ/3 else (1-δ)/(1+δ)
/-- Optimal error for the right component as a function of gap. -/
def rightCurve (δ:ℝ) : ℝ := if δ<1/2 then (1-δ)/(1+δ) else 1/3
/-- The two tested gaps, one quarter and three quarters. -/
def twoGaps : Set ℝ := {1/4,3/4}
/-- The unaltered parameter space has one full-weight branch with the optimal error infimum for every gap. -/
theorem raw_single_branch :
    ∃ c : Branch (id : Weights → Weights), branchWeights id c = univ ∧
      ∀ δ : ℝ, value (branchWeights id c) δ = E 0 δ := by sorry
/-- The new presentation has exactly two branches with the stated four distinct gapwise costs. -/
theorem artificial_exact :
    ∃ l r : Branch artificial, l ≠ r ∧ (∀ c : Branch artificial, c = l ∨ c = r) ∧
      value (branchWeights artificial l) (1/4) = 2/3 ∧
      value (branchWeights artificial l) (3/4) = 1/7 ∧
      value (branchWeights artificial r) (1/4) = 3/5 ∧
      value (branchWeights artificial r) (3/4) = 1/3 := by sorry
/-- No one branch is optimal at both gaps. -/
theorem artificial_no_common_optimum :
    ¬ ∃ c : Branch artificial, value (branchWeights artificial c) (1/4) = E 0 (1/4) ∧
      value (branchWeights artificial c) (3/4) = E 0 (3/4) := by sorry
/-- The full curves cross at a common unattained infimum. The right branch has the same two-gap minimax value as the unrestricted model. -/
theorem artificial_section74 :
    ∃ l r:Branch artificial,l≠r ∧ (∀ c:Branch artificial,c=l∨c=r) ∧
      (∀ δ∈Ioo (0:ℝ) 1,value (branchWeights artificial l) δ=leftCurve δ ∧
        value (branchWeights artificial r) δ=rightCurve δ) ∧
      (∀ δ∈Ioo (0:ℝ) (1/2),value (branchWeights artificial r) δ<value (branchWeights artificial l) δ) ∧
      (∀ δ∈Ioo (1/2:ℝ) 1,value (branchWeights artificial l) δ<value (branchWeights artificial r) δ) ∧
      (∀ c:Branch artificial,value (branchWeights artificial c) (1/2)=1/3 ∧
        ¬∃ z∈branchWeights artificial c,Fits (affine z) (1/2) (1/3)) ∧
      sInf (fixedBounds twoGaps (branchWeights artificial l))=2/3 ∧
      sInf (fixedBounds twoGaps (branchWeights artificial r))=3/5 ∧
      sInf (fixedBounds twoGaps (univ:Set (Weights)))=3/5 := by sorry
end BookSeven
/-! ## Sharpness at the last refinement -/
namespace StructureCompetition.Intrinsic
/-- Real Euclidean space of dimension n. -/
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
/-- A connected proper model with one-component sphere coverage before the last step and a precise error threshold afterwards. -/
def Coverage {E : Type*} [TopologicalSpace E] {d : ℕ} (s : Set E)
    (f : s → V d) (r : ℕ) :=
  let K := Metric.sphere (0 : V d) 1
  IsClosed s ∧ IsConnected s ∧ IsProperMap f ∧ Function.Surjective f ∧
  (∀ j < d, ∃ c : ConnectedComponents (glaeserIter f j),
    K ⊆ closure (f '' (Subtype.val '' (ConnectedComponents.mk ⁻¹' {c})))) ∧
  (∀ k, 1 ≤ k → k < r →
    0 < W (fun c : ConnectedComponents (glaeserIter f d) =>
      f '' (Subtype.val '' (ConnectedComponents.mk ⁻¹' {c}))) K k ∧
    0 < W_M f K k ∧ 0 < W_R f K k) ∧
  (W (fun c : ConnectedComponents (glaeserIter f d) =>
    f '' (Subtype.val '' (ConnectedComponents.mk ⁻¹' {c}))) K r = 0 ∧
   W_M f K r = 0 ∧ W_R f K r = 0)
end StructureCompetition.Intrinsic
namespace StructureCompetition.Triangulation
open Set Intrinsic RealProjection SemiGeometry
variable {X ι : Type} [PseudoMetricSpace X]
/-- Every target point belongs to one of the selected closed output sets. -/
def Covers (S : ι → Set X) (K : Set X) (T : Finset ι) :=
  ∀ x ∈ K, ∃ i ∈ T, x ∈ closure (S i)
/-- A smallest cover of the indicated size with distinct closed outputs and a private witness for each member. -/
def LeastCover (S : ι → Set X) (K : Set X) (r : ℕ) :=
  ∃ T : Finset ι, T.card = r ∧ Covers S K T ∧
    (∀ U : Finset ι, Covers S K U → r ≤ U.card) ∧
    InjOn (fun i => closure (S i)) (T : Set ι) ∧
    ∀ i ∈ T, ∃ x ∈ K, x ∈ closure (S i) ∧ ∀ j ∈ T, j ≠ i → x ∉ closure (S j)
/-- The last refinement equals the stable core and all three indicated policies have the same least cover size. -/
def ExactLast {P : Type} [TopologicalSpace P] {d : ℕ} (f : P → V d) (r : ℕ) :=
  let K := Metric.sphere (0 : V d) 1
  glaeserIter f d = stableCore f ∧
  LeastCover (fun c : ConnectedComponents (glaeserIter f d) =>
    f '' (Subtype.val '' (ConnectedComponents.mk ⁻¹' {c}))) K r ∧
  LeastCover (fun c => f '' stableComponentSet f c) K r ∧
  LeastCover (fun c => f '' componentSet f c) K r
/-- Existence of proper examples with the prescribed final cost for every listed dimension and cover size. -/
theorem sharp_count (d r : ℕ) (h : d = 1 ∧ r = 2 ∨ 2 ≤ d ∧ 2 ≤ r) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (s : Set E) (π : E →ₗ[ℝ] V d),
      Semi (fun z => z ∈ s) ∧
      Semi (fun z => z ∈ Diagram (Subtype.val : s → E) (fun p => π p.val)) ∧
      Coverage s (fun p => π p.val) r ∧ ExactLast (fun p : s => π p.val) r := by sorry
end StructureCompetition.Triangulation
end
