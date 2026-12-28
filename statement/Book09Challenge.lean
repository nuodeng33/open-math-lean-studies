module
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Tactic.Linarith

/-!
# Binary modes, angular criteria and weighted covers

Chapter 9 of *Structural Competition in Computation*, second edition.
The first two sections treat the spectral-to-Frobenius ratio on full tensors
and its counterpart on symmetric binary forms. These have different local
minimizers. The last sections concern homogeneous polynomial maps in the plane,
their products and the finite covering problem that results when a target can
choose the coordinate weights.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
/-! ## Full real tensors with one binary mode -/
namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
/-- Real Euclidean space of the specified dimension. -/
abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
/-- The Hilbert tensor product of the binary factor and the factor of dimension n. -/
abbrev Domain (n : ℕ) := Vec 2 ⊗[ℝ] Vec n
/-- Full real two-slice tensor interpreted as a linear map into the m-dimensional output. -/
abbrev Tensor (m n : ℕ) := Domain n →L[ℝ] Vec m
section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
/-- Squared Frobenius norm, the trace of the adjoint times the map. -/
def energy (A : E →L[ℝ] F) : ℝ :=
  LinearMap.trace ℝ E ((LinearMap.adjoint A.toLinearMap).comp A.toLinearMap)
end
section
variable {m n : ℕ} {T : Tensor m n}
/-- The Frobenius norm of the full tensor. -/
def frobenius (T : Tensor m n) := Real.sqrt (energy T)
/-- All pairs of unit vectors in the two input factors. -/
def unitPairs (n : ℕ) : Set (Vec 2 × Vec n) :=
  Metric.sphere 0 1 ×ˢ Metric.sphere 0 1
/-- Output norms on unit product inputs. -/
def tests (T : Tensor m n) : Set ℝ :=
  (fun z : Vec 2 × Vec n => ‖T (z.1 ⊗ₜ[ℝ] z.2)‖) '' unitPairs n
/-- The supremum of the output norms on unit product inputs. -/
def spectral (T : Tensor m n) := sSup (tests T)
/-- Spectral norm divided by Frobenius norm. -/
def ratio (T : Tensor m n) := spectral T / frobenius T
/-- A unit product input attaining the spectral norm. -/
def Contact (T : Tensor m n) (u : Vec 2) (v : Vec n) : Prop :=
  ‖u‖=1 ∧ ‖v‖=1 ∧ ‖T (u ⊗ₜ[ℝ] v)‖=spectral T
/-- A nonzero tensor of least ratio among all nonzero tensors of its format. -/
def GlobalMinimum (T : Tensor m n) : Prop := T≠0 ∧ ∀ U : Tensor m n, U≠0 → ratio T ≤ ratio U
/-- A local minimum in the space of nonzero tensors. -/
def LocalMinimum (T : Tensor m n) : Prop :=
  T≠0 ∧ IsLocalMinOn ratio {U : Tensor m n | U≠0} T
/-- Tensor associated to three vectors via the real inner product. -/
def pure (u : Vec 2) (v : Vec n) (w : Vec m) : Tensor m n :=
  (innerSL ℝ (u ⊗ₜ[ℝ] v)).smulRight w
/-- The cone of pure tensors, including the zero tensor. -/
def RankOneCone (Z : Tensor m n) : Prop :=
  ∃ u v w, Z = pure u v w
-- Keep the topological group instance of the projection module.
section
set_option linter.auxLemma false
@[local instance 2000] theorem Nearest._proof_1 {m : ℕ} :
    type_of% (LocalMinimum._proof_1 (m := m)) := SeminormedAddCommGroup.toIsTopologicalAddGroup
/-- A Frobenius-nearest point in the rank-one cone. -/
def Nearest (T Z : Tensor m n) : Prop :=
  RankOneCone Z ∧ ∀ W : Tensor m n, RankOneCone W → frobenius (T-Z) ≤ frobenius (T-W)
end
/-- The dimension-dependent spectral unit energy bound with the odd-square correction. -/
def capacity (m n : ℕ) : ℝ :=
  if m=n ∧ Odd n then 2*(n:ℝ)-1 else 2*(n:ℝ)
/-- Every local minimum in the stated dimensions is global, has a common contact vector and admits a real-indexed injection of nearest pure tensors. -/
theorem binary_mode (hn : 2≤n) (hm : n≤m) (h : LocalMinimum T) :
    GlobalMinimum T ∧ (ratio T)^2 = 1/(if m=n ∧ Odd n then 2*(n:ℝ)-1 else 2*(n:ℝ)) ∧
      (∃ v, ‖v‖=1 ∧ ∀ x, ‖x‖=1 → Contact T x v) ∧
      ∃ P : ℝ → Tensor m n, Function.Injective P ∧ ∀ t, Nearest T (P t) := by sorry
end
variable {n m : ℕ}
/-- The squared distance to some spectrally normalized minimizer is bounded by the energy deficit times a dimension-independent constant. -/
theorem stability_nine {T : Tensor m n} (hn : 0<n) (hm : n≤m) (hs : spectral T=1) :
    ∃ U : Tensor m n, spectral U=1 ∧ GlobalMinimum U ∧
      frobenius (T-U)^2 ≤ (if m=n ∧ Odd n then (9:ℝ) else 5)*(capacity m n-energy T) := by sorry
/-- A three-by-two output/input example with prescribed deficit shows that linear order in the squared-distance estimate cannot be improved. -/
theorem sharp_stability {η : ℝ} (hη : η ∈ Set.Icc (0:ℝ) 1) :
    ∃ T : Tensor 3 2, spectral T=1 ∧ capacity 3 2-energy T=η ∧
      ∀ U : Tensor 3 2, spectral U=1 → GlobalMinimum U → η/2 ≤ frobenius (T-U)^2 := by sorry
end StructureCompetition.BinaryMode
/-! ## Symmetric binary forms -/
namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set Real
open scoped Polynomial
variable {d : ℕ} {P : ℝ[X]}
/-- Coefficients of a binary form of degree d, recorded as a polynomial of degree at most d. -/
def Form (d : ℕ) (P : ℝ[X]) := P.natDegree ≤ d
/-- Homogenize the coefficient list in the two real coordinates. -/
def hom (d : ℕ) (P : ℝ[X]) (x y : ℝ) :=
  ∑ j ∈ Finset.range (d+1), P.coeff j*x^(d-j)*y^j
/-- Bombieri inner product with reciprocal binomial weights. -/
def pair (d : ℕ) (P Q : ℝ[X]) : ℝ :=
  ∑ j ∈ Finset.range (d+1), P.coeff j * Q.coeff j / (d.choose j : ℝ)
/-- Squared Bombieri norm. -/
def energy (d : ℕ) (P : ℝ[X]) := pair d P P
/-- The Bombieri norm of the coefficient vector. -/
def bombieri (d : ℕ) (P : ℝ[X]) := Real.sqrt (energy d P)
section
set_option linter.auxLemma false
@[local instance 2000] theorem period._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
/- Lean records the proofs needed for real numerals in each original file.
The following local instances keep these proofs attached to their own
definitions when those files are displayed together. -/
/-- Half-open set of representatives for unoriented lines. -/
def period := Set.Ioc (-(π/2)) (π/2)
end
/-- Restriction of the homogeneous form to the unit circle. -/
def traceForm (d : ℕ) (P : ℝ[X]) (t : ℝ) := hom d P (cos t) (sin t)
section
set_option linter.auxLemma false
attribute [local instance 2000] period._proof_1
/-- Absolute values on a closed semicircle. -/
def values (d : ℕ) (P : ℝ[X]) :=
  (fun t => |traceForm d P t|) '' Set.Icc (-(π/2)) (π/2)
end
/-- The spectral norm on the unit circle. -/
def spectral (d : ℕ) (P : ℝ[X]) := sSup (values d P)
/-- Spectral norm divided by Bombieri norm. -/
def ratio (d : ℕ) (P : ℝ[X]) := spectral d P / bombieri d P
/-- Membership in the spectral unit ball. -/
def Feasible (d : ℕ) (P : ℝ[X]) := spectral d P ≤ 1
/-- A nonzero form locally minimizing the ratio in the Bombieri topology. -/
def LocalMinimum (d : ℕ) (P : ℝ[X]) :=
  Form d P ∧ P≠0 ∧ ∃ r : ℝ, 0<r ∧ ∀ Q, Form d Q → Q≠0 →
    energy d (Q-P)<r → ratio d P≤ratio d Q
/-- A local maximum of the energy on the spectral unit ball. -/
def LocalMaximum (d : ℕ) (P : ℝ[X]) :=
  Form d P ∧ Feasible d P ∧ ∃ r : ℝ, 0<r ∧ ∀ Q, Form d Q →
    Feasible d Q → energy d (Q-P)<r → energy d Q≤energy d P
/-- A global maximum of the energy on the spectral unit ball. -/
def GlobalMaximum (d : ℕ) (P : ℝ[X]) :=
  Form d P ∧ Feasible d P ∧ ∀ Q, Form d Q → Feasible d Q → energy d Q≤energy d P
section
set_option linter.auxLemma false
@[local instance 2000] theorem wave._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
/-- The coefficient polynomial of a phase-shifted degree-d harmonic of unit amplitude. -/
def wave (d : ℕ) (a : ℝ) :=
  ∑ j ∈ Finset.range (d+1), C (cos (a+j*(π/2)) * (d.choose j : ℝ)) * X^j
end
/-- The radial form of degree twice n. -/
def radial (n : ℕ) : ℝ[X] := (1+X^2)^n
/-- A form equal to a phase-shifted unit harmonic. -/
def Harmonic (d : ℕ) (P : ℝ[X]) := ∃ a, P=wave d a
/-- In even degree one of the two signed unit radial forms. -/
def RadialPoint (d : ℕ) (P : ℝ[X]) :=
  ∃ n : ℕ, d=2*n ∧ (P=radial n ∨ P= -radial n)
/-- The coefficient representation of a linear form. -/
def lin (a b : ℝ) : ℝ[X] := X*C b+C a
/-- A power of a linear form. -/
def atom (d : ℕ) (a b : ℝ) := lin a b ^ d
/-- A pure power pointing along the unit vector at angle s. -/
def axis (d : ℕ) (s : ℝ) := atom d (cos s) (sin s)
/-- A linear combination of two pure powers. -/
def twoAxes (d : ℕ) (s t a b : ℝ) := a • axis d s + b • axis d t
/-- Two orthogonal pure powers with coefficients of absolute value one. -/
def DoubleAxis (d : ℕ) (P : ℝ[X]) :=
  ∃ s∈period, ∃ t∈period, cos (s-t)=0 ∧
    ∃ a b : ℝ, |a|=1 ∧ |b|=1 ∧ P=twoAxes d s t a b
/-- A cubic whose spectral normalization has the two-axis form. -/
def CubicException (d : ℕ) (P : ℝ[X]) :=
  d=3 ∧ DoubleAxis d ((spectral d P)⁻¹ • P)
/-- For all sufficiently small radii there is a perturbation improving the ratio by at least a positive constant times the indicated power. -/
def Improves (d : ℕ) (P : ℝ[X]) (q : ℕ) :=
  ∃ c : ℝ, 0<c ∧ ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ Q, Form d Q ∧ Q≠0 ∧
    bombieri d (Q-P)≤δ ∧ c*δ^q≤ratio d P-ratio d Q
/-- After spectral normalization the local ratio minima in degree at least three are precisely the harmonic and radial forms. -/
theorem ratio_classification (hd : 3≤d) (hp : Form d P) (hn : P≠0) :
    LocalMinimum d P ↔
      Harmonic d ((spectral d P)⁻¹ • P) ∨ RadialPoint d ((spectral d P)⁻¹ • P) := by sorry
/-- Local energy maxima that are not global are exactly the signed radial points. -/
theorem local_nonglobal_iff (hd : 3≤d) :
    LocalMaximum d P ∧ ¬GlobalMaximum d P ↔ RadialPoint d P := by sorry
/-- Sharp lower bound on the squared ratio and its harmonic equality cases. -/
theorem sharp_ratio (hd : 3≤d) (hp : Form d P) (hn : P≠0) :
    1/2^(d-1) ≤ ratio d P^2 ∧
      (ratio d P^2=1/2^(d-1) ↔ Harmonic d ((spectral d P)⁻¹ • P)) := by sorry
/-- Quadratic descent is available exactly off the local minima and the exceptional cubics. -/
theorem quadratic_iff (hd : 3≤d) (hp : Form d P) (hn : P≠0) :
    Improves d P 2 ↔ ¬LocalMinimum d P ∧ ¬CubicException d P := by sorry
/-- At an exceptional cubic the best possible local improvement has exact cubic order. -/
theorem exact_cubic (hp : Form d P) (hn : P≠0) (he : CubicException d P) :
    ∃ c C r : ℝ, 0<c ∧ 0<C ∧ 0<r ∧ ∀ δ∈Ioc (0:ℝ) r,
      (∃ Q, Form d Q ∧ Q≠0 ∧ bombieri d (Q-P)≤δ ∧ c*δ^3≤ratio d P-ratio d Q) ∧
      ∀ Q, Form d Q → Q≠0 → bombieri d (Q-P)≤δ → ratio d P-ratio d Q≤C*δ^3 := by sorry
end StructureCompetition.BinaryForms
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
/-- Union of all restrictions that are open maps to the original closed output space. -/
def stableCore (f : P → X) : Set P :=
  ⋃ (S : Set P) (_ : IsOpenMap (restrictToTarget f S)), S
/-- A connected component of the stable core viewed in the original space. -/
def stableComponentSet (f : P → X) (c : ConnectedComponents (stableCore f)) : Set P :=
  Subtype.val '' (ConnectedComponents.mk ⁻¹' {c})
/-- Adjoin a positive interval above each stable point and a zero level above every point. -/
def universalSpace (f : P → X) : Set (P × ℝ) :=
  (Set.univ ×ˢ ({0} : Set ℝ)) ∪ (stableCore f ×ˢ Set.Ioc (0 : ℝ) 1)
/-- Drop the extra interval coordinate. -/
def universalProj (f : P → X) (x : universalSpace f) : P :=
  x.1.1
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
/-- Adaptive error using the stable components. -/
noncomputable def W_inf_M (f : P → X) (K : Set X) : ℝ :=
  W_inf (fun c => f '' stableComponentSet f c) K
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
/-- A map with polynomial composites against all linear functionals. -/
def PMap (f : E → F) := ∀ ℓ : F →ₗ[ℝ] ℝ, IsPoly (fun x => ℓ (f x))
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
/-! ## The angular criterion in all real norms -/
namespace StructureCompetition.Angular
open Real Set Filter Topology Polynomial Metric
open scoped Polynomial ENNReal
variable {d : ℕ} {f : ℂ → ℂ} {φ : ℝ → ℝ} {ν : ℤ}
/-- Evaluate the two real homogeneous forms encoded by one complex polynomial. -/
def evaluate (d : ℕ) (p : ℂ[X]) (z : ℂ) :=
  ∑ i∈Finset.range (d+1), p.coeff i*(z.re:ℂ)^(d-i)*(z.im:ℂ)^i
/-- A homogeneous polynomial map of the plane specified by a complex coefficient list of length at most d plus one. -/
def Planar (d : ℕ) (f : ℂ → ℂ) := ∃ p : ℂ[X], p.natDegree≤d ∧ f=evaluate d p
/-- The point of the complex unit circle at angle t. -/
def ray (t : ℝ) : ℂ := Complex.exp (t*Complex.I)
/-- Reconstruction of a complex value from its modulus and a specified argument. -/
def directed (z : ℂ) (t : ℝ) := z=‖z‖ • ray t
/-- The polynomial map has no zero on the unit circle. -/
def RegularRays (f : ℂ → ℂ) := ∀ t, f (ray t)≠0
/-- A real analytic argument of the image direction with the specified winding law over a half-turn. -/
structure Lift (f : ℂ → ℂ) (φ : ℝ → ℝ) (ν : ℤ) : Prop where
  regular : RegularRays f
  analytic : ∀ t, AnalyticAt ℝ φ t
  value : ∀ t, directed (f (ray t)) (φ t)
  half : ∀ t, φ (t+π)=φ t+(ν:ℝ)*π
/-- A positive-degree surjective homogeneous polynomial pair together with its analytic angular data. -/
structure MapData (d : ℕ) (f : ℂ → ℂ) (φ : ℝ → ℝ) (ν : ℤ) : Prop extends Lift f φ ν where
  form : Planar d f
  degree : 0<d
  onto : Function.Surjective f
/-- Infimum of the argument lift. -/
def bottom (φ : ℝ → ℝ) := sInf (range φ)
/-- Supremum of the argument lift. -/
def top (φ : ℝ → ℝ) := sSup (range φ)
/-- The range length used when the winding number is zero. -/
def amplitude (φ : ℝ → ℝ) := top φ-bottom φ
/-- A nondegenerate closed interval of strict increase or strict decrease. -/
def MonotonePiece (φ : ℝ → ℝ) (a b : ℝ) :=
  a<b ∧ (StrictMonoOn φ (Icc a b) ∨ StrictAntiOn φ (Icc a b))
/-- An interval maximal among all such intervals by inclusion. -/
def MaximalPiece (φ : ℝ → ℝ) (a b : ℝ) :=
  MonotonePiece φ a b ∧ ∀ x y, x≤a → b≤y → MonotonePiece φ x y → x=a ∧ y=b
section
set_option linter.auxLemma false
@[local instance 2000] theorem ShortPieces._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
/-- Every maximal monotone interval sweeps strictly less than a full turn. -/
def ShortPieces (φ : ℝ → ℝ) := ∀ a b, MaximalPiece φ a b → |φ b-φ a|<2*π
end
/-- Every proper surjection of positive degree admits the required angular data. -/
theorem Planar.map_data (h : Planar d f) (hd : 0<d) (hp : IsProperMap f)
    (hs : Function.Surjective f) : ∃ φ ν, MapData d f φ ν := by sorry
/-- Exact criterion for positive one-component stable error, with equality of sphere and ball errors and vanishing adaptive error. -/
theorem angular_criterion (h : MapData d f φ ν) (N : RealNorm ℂ) :
    (0<W_M (WithNorm.ofX N ∘ f) (sphere (0:WithNorm N) 1) 1 ↔
      ν=0 ∧ amplitude φ=2*π ∧ ShortPieces φ) ∧
    (∀ j, W_M (WithNorm.ofX N ∘ f) (closedBall (0:WithNorm N) 1) j=
      W_M (WithNorm.ofX N ∘ f) (sphere (0:WithNorm N) 1) j) ∧
    W_inf_M (WithNorm.ofX N ∘ f) (sphere (0:WithNorm N) 1)=0 ∧
    W_inf_M (WithNorm.ofX N ∘ f) (closedBall (0:WithNorm N) 1)=0 := by sorry
/-- For each fixed norm the admitting degrees are precisely the even degrees starting at six. -/
theorem positive_stable_degree_iff (N : RealNorm ℂ) (d : ℕ) :
    (∃ f : ℂ → ℂ, Planar d f ∧ 0<d ∧ IsProperMap f ∧ Function.Surjective f ∧
      0 < W_M (WithNorm.ofX N ∘ f) (Metric.sphere (0:WithNorm N) 1) 1) ↔
    6 ≤ d ∧ Even d := by sorry
/-- An arbitrarily small coefficient perturbation within the degree removes strict advantage for all norms while retaining properness and surjectivity. -/
theorem coefficient_perturbation_removes_advantage {d : ℕ} {f : ℂ → ℂ}
    (hf : Planar d f) (hd : 0<d) (proper : IsProperMap f) (onto : Function.Surjective f)
    (N : RealNorm ℂ)
    (strict : 0<W_M (WithNorm.ofX N ∘ f) (Metric.sphere (0:WithNorm N) 1) 1) :
    ∃ p q : ℂ[X], p.natDegree≤d ∧ q.natDegree≤d ∧ evaluate d p=f ∧
      (∀ i : ℕ, Tendsto (fun ε : ℝ => (p + C (ε:ℂ)*q).coeff i) (𝓝 0) (𝓝 (p.coeff i))) ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0,
        let g := evaluate d (p + C (ε:ℂ)*q)
        (p + C (ε:ℂ)*q).natDegree≤d ∧ IsProperMap g ∧ Function.Surjective g ∧
        ∀ M : RealNorm ℂ, W_M (WithNorm.ofX M ∘ g) (Metric.sphere (0:WithNorm M) 1) 1=0 := by sorry
/-! ## The explicit degree-six family -/
section
set_option linter.auxLemma false
@[local instance 2000] theorem sixReal._proof_2 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
@[local instance 2000] theorem sixReal._proof_1 : Nat.AtLeastTwo (9 + 1) := Nat.instAtLeastTwoHAddOfNat 9
/-- Real polynomial of the sextic example. -/
def sixReal (x y : ℝ) := y^6+10*x*y^5-2*x^2*y^4-2*x^4*y^2-10*x^5*y+x^6
end
/-- Imaginary polynomial of the sextic example before scaling. -/
def sixImag (x y : ℝ) := x^2*y^2*(x^2-y^2)
/-- The planar pair with imaginary part scaled by η. -/
def sextic (η : ℝ) (z : ℂ) : ℂ :=
  ↑(sixReal z.re z.im)+↑(η*sixImag z.re z.im)*Complex.I
/-- Squared Euclidean modulus viewed as a complex scalar. -/
def normQuad (z : ℂ) : ℂ := (z.re : ℂ)^2+(z.im : ℂ)^2
/-- For each even degree at least six a single radial extension of the sextic works for every norm. -/
theorem sextic_all_even_degrees (j : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ g : ℂ → ℂ, Planar (6+2*j) g ∧ IsProperMap g ∧ Function.Surjective g ∧
      (∀ z, g z = (normQuad z)^j * sextic η z) ∧
      (∀ N : RealNorm ℂ,
        0 < W_M (WithNorm.ofX N ∘ g) (Metric.sphere (0:WithNorm N) 1) 1) := by sorry
/-- Zero-winding argument lift of the positive-parameter sextic normalized at the positive real axis. -/
structure SixLift (η : ℝ) (φ : ℝ → ℝ) : Prop extends Lift (sextic η) φ 0 where
  positive : 0<η
  start : φ 0=0
section
set_option linter.auxLemma false
@[local instance 2000] theorem golden._proof_2 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
@[local instance 2000] theorem golden._proof_1 : Nat.AtLeastTwo (4 + 1) := Nat.instAtLeastTwoHAddOfNat 4
/-- The positive root of x squared plus x equals one. -/
def golden := (Real.sqrt 5-1)/2
end
/-- The distinguished angle given by the arctangent of the positive root. -/
def bend := arctan golden
/-- All nonnegative multiples of rays whose angles lie in the given set. -/
def coneOver (T : Set ℝ) := {z : ℂ | ∃ t∈T, ∃ r : ℝ, 0≤r ∧ z=r • ray t}
/-- Closed angular sector including its vertex. -/
def arcCone (a b : ℝ) := coneOver (Icc a b)
/-- Closure of the image of one actual stable component. -/
abbrev outSet {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : E → F) (c : ConnectedComponents (stableCore f)) :=
  closure (f '' stableComponentSet f c)
section
variable {η : ℝ} {φ : ℝ → ℝ}
/-- A normalized analytic lift exists for every positive scaling parameter. -/
theorem six_exists (hη : 0<η) : ∃ φ, SixLift η φ := by sorry
/-- Every component output closure is one of the two displayed sectors or a sector of angular length less than π. -/
theorem SixLift.complete_output_arc_lengths (h : SixLift η φ)
    (C : ConnectedComponents (stableCore (sextic η))) :
    outSet (sextic η) C = arcCone 0 (2*π-φ bend) ∨
    outSet (sextic η) C = arcCone (φ bend) (2*π) ∨
    ∃ a b : ℝ, a≤b ∧ b-a<π ∧ outSet (sextic η) C=arcCone a b := by sorry
end
end StructureCompetition.Angular
/-! ## Product maps and weighted menu loss -/
namespace StructureCompetition.Angular
open Set Real Topology RealProjection SemiGeometry
open scoped ENNReal
section
variable {P F : Type*} [TopologicalSpace P] [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- Closed under nonnegative real scaling. -/
def Conical (A : Set F) := ∀ t : ℝ, 0≤t → ∀ x∈A, t • x∈A
end
/-- The sextic applied independently to each complex coordinate. -/
abbrev sexticProduct (η : ℝ) (s : ℕ) : (Fin s → ℂ) → Fin s → ℂ :=
  Pi.map (fun _ : Fin s => sextic η)
/-- Two stable outputs covering the plane and dominating all components, each conical with a private unit direction. -/
structure BinaryOutputs {E : Type*} [TopologicalSpace E] (f : E → ℂ) where
  component : Bool → ConnectedComponents (stableCore f)
  covers : ∀ z : ℂ, ∃ b, z ∈ outSet f (component b)
  dominates : ∀ c, ∃ b, outSet f c ⊆ outSet f (component b)
  scales : ∀ b, Conical (outSet f (component b))
  privatePoint : Bool → ℂ
  unit : ∀ b, ‖privatePoint b‖ = 1
  separated : ∀ b, privatePoint b ∉ outSet f (component (!b))
section
set_option linter.auxLemma false
@[local instance 2000] theorem sexticError._proof_4 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
@[local instance 2000] theorem sexticError._proof_2 : Nat.AtLeastTwo (4 + 1) := Nat.instAtLeastTwoHAddOfNat 4
@[local instance 2000] theorem sexticError._proof_1 : Nat.AtLeastTwo (9 + 1) := Nat.instAtLeastTwoHAddOfNat 9
@[local instance 2000] theorem sexticError._proof_3 : Nat.AtLeastTwo (499 + 1) := Nat.instAtLeastTwoHAddOfNat 499
/-- The explicit one-block error constant for the sextic. -/
def sexticError (η : ℝ) := Real.sqrt ((1+10*Real.sqrt 5/Real.sqrt (500+η^2))/2)
end
section
variable {E : Type*} [TopologicalSpace E] {f : E → ℂ}
/-- Apply the same planar-output map to each factor. -/
abbrev factorProduct (f : E → ℂ) (s : ℕ) : (Fin s → E) → Fin s → ℂ :=
  Pi.map (fun _ : Fin s => f)
/-- Product of the indicated output sets in the chosen block norm. -/
def lpBox {s : ℕ} (p : ℝ≥0∞) (A : Fin s → Set ℂ) :
    Set (PiLp p (fun _ : Fin s => ℂ)) := {z | ∀ i, z i ∈ A i}
namespace BinaryOutputs
variable (h : BinaryOutputs f)
/-- Choose one of the two output sets independently in each coordinate according to the word. -/
abbrev wordBox {s : ℕ} (p : ℝ≥0∞) (τ : Fin s → Bool) :=
  lpBox p (fun i => outSet f (h.component (τ i)))
end BinaryOutputs
end
/-- Sum of the coordinate weights where two words differ. -/
def disagreement {s : ℕ} (w : Fin s → ℝ) (σ τ : Fin s → Bool) : ℝ :=
  ∑ i, if σ i = τ i then 0 else w i
/-- Best available weighted mismatch, ranging over target words and all probability weights. -/
def cubeValues {s : ℕ} (T : Finset (Fin s → Bool)) (ht : T.Nonempty) : Set ℝ :=
  {x | ∃ (σ : Fin s → Bool) (w : Fin s → ℝ), (∀i,0≤w i) ∧ ∑i,w i=1 ∧
    x=T.inf' ht (disagreement w σ)}
/-- A single homogeneous degree-six polynomial map acts on a connected domain of real dimension twice the block count. -/
theorem sextic_product_space (η : ℝ) (s : ℕ) :
    Module.finrank ℝ (Fin s → ℂ) = 2*s ∧
    IsConnected (univ : Set (Fin s → ℂ)) ∧
    PMap (sexticProduct η s) ∧
    ∀ t : ℝ, ∀ x, sexticProduct η s (t • x) = t^6 • sexticProduct η s x := by sorry
/-- The binary optimum is the attained minimum over semialgebraic presentations under both rules. -/
theorem sextic_product_semialgebraic_minimum {η : ℝ} (he : 0<η) {s : ℕ} (hs : 0<s)
    (p : ℝ≥0∞) [Fact (1≤p)] :
    let F : (Fin s → ℂ) → PiLp p (fun _ : Fin s => ℂ) := WithLp.toLp p ∘ sexticProduct η s
    let K := Metric.sphere (0 : PiLp p (fun _ : Fin s => ℂ)) 1
    ∃ h : BinaryOutputs (sextic η), ∀ j ≥1,
      IsLeast (robustCosts id F K j) (W (h.wordBox p) K j) ∧
      IsLeast (stableCosts id F K j) (W (h.wordBox p) K j) := by sorry
/-- The exact number of stable outputs needed to cover a sphere for any real norm is two to the number of blocks. -/
theorem sextic_product_sphere_cover_number {η : ℝ} (hp : 0<η) {s : ℕ} (hs : 0<s)
    (N : RealNorm (Fin s → ℂ)) :
    IsLeast {n : ℕ | ∃ S : Finset (ConnectedComponents (stableCore (sexticProduct η s))),
      S.card = n ∧ ∀ z : Fin s → ℂ, N z = 1 → ∃ c∈S, z∈outSet (sexticProduct η s) c} (2^s) := by sorry
/-- Even an arbitrary continuous surjection coupling the blocks cannot reduce the stable cover size. -/
theorem sextic_coupled_cover_lower {η : ℝ} (hp : 0<η) {s : ℕ} (hs : 0<s)
    (N : RealNorm (Fin s → ℂ)) {Q : Type*} [TopologicalSpace Q]
    (q : Q → Fin s → ℂ) (hc : Continuous q) (hq : Function.Surjective q)
    (T : Finset (ConnectedComponents (stableCore (sexticProduct η s ∘ q))))
    (cover : ∀ z : Fin s → ℂ, N z=1 → ∃ c∈T, z∈outSet (sexticProduct η s ∘ q) c) :
    2^s ≤ T.card := by sorry
/-- In the maximum block norm every smaller positive budget gives the one-block error. -/
theorem sextic_product_max_error {η : ℝ} (hp : 0<η) {s j : ℕ}
    (hs : 0<s) (hj : 1≤j) (short : j<2^s) :
    W_M (sexticProduct η s) (Metric.sphere (0: Fin s → ℂ) 1) j = sexticError η := by sorry
/-- For finite block exponent every nonempty binary menu has exactly the error prescribed by its weighted mismatch. -/
theorem sextic_weighted_formula {η : ℝ} (he : 0<η) :
    ∃ h : BinaryOutputs (sextic η), ∀ {s : ℕ}, 0<s → ∀ (p : ℝ≥0∞) [Fact (1≤p)],
      0<p.toReal → ∀ (T : Finset (Fin s → Bool)) (ht : T.Nonempty),
      menuErr (h.wordBox p) (Metric.sphere (0 : PiLp p (fun _ : Fin s => ℂ)) 1) T ht =
        sexticError η * sSup (cubeValues T ht) ^ (1/p.toReal) := by sorry
variable {P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]
/-- The binary optimum bounds every presentation with the indicated components and is attained simultaneously by the canonical presentation. -/
theorem BinaryOutputs.lp_presentation_minimum {s : ℕ} (hs : 0<s) {f : P → ℂ}
    (h : BinaryOutputs f) (p : ℝ≥0∞) [Fact (1≤p)] :
    let F : (Fin s → P) → PiLp p (fun _ : Fin s => ℂ) := WithLp.toLp p ∘ factorProduct f s
    let K := Metric.sphere (0 : PiLp p (fun _ : Fin s => ℂ)) 1
    let A := h.wordBox (s:=s) p
    (∀ (Q : Type _) [TopologicalSpace Q] (q : Q → Fin s → P),
      Continuous q → Function.Surjective q →
      ∀ [Nonempty (ConnectedComponents (robustLocus (F ∘ q)))], ∀ j≥1,
        W A K j ≤ W_R (F ∘ q) K j) ∧
    (∀ (Q : Type _) [TopologicalSpace Q] (q : Q → Fin s → P),
      Continuous q → Function.Surjective q →
      ∀ [Nonempty (ConnectedComponents (stableCore (F ∘ q)))], ∀ j≥1,
        W A K j ≤ W_M (F ∘ q) K j) ∧
    (Continuous (universalProj F) ∧ Function.Surjective (universalProj F) ∧
      ∀ j≥1, W_R (F ∘ universalProj F) K j = W A K j ∧
        W_M (F ∘ universalProj F) K j = W A K j) := by sorry
end StructureCompetition.Angular
/-! ## Finite covers of the weighted Boolean cube -/
namespace StructureCompetition.Angular.WeightedCube
open Finset Real Stirling
variable {s : ℕ}
/-- A binary word of length s. -/
abbrev Word (s : ℕ) := Fin s → Bool
/-- Encode truth by one and falsity by minus one. -/
def signBit (b : Bool) : ℝ := if b then 1 else -1
/-- Linear functional of the sign vector corresponding to a word. -/
def cutValue (z : Fin s → ℝ) (τ : Word s) : ℝ := ∑ i, z i * signBit (τ i)
/-- Coordinatewise complementary word. -/
def opposite (τ : Word s) : Word s := fun i=>!τ i
/-- Support function values over real coefficient vectors of unit one-norm. -/
def supportScores (T : Finset (Word s)) (ht:T.Nonempty) : Set ℝ :=
  (fun z => T.sup' ht (cutValue z)) '' {z : Fin s→ℝ | ∑i,|z i|=1}
/-- The zero word and the words with a single zero among ones. -/
def simplexWord {s : ℕ} : Option (Fin s) → Word s
  | none => fun _=>false
  | some j => fun i=>decide (i≠j)
/-- The finite family of these simplex words. -/
def simplexMenu (s : ℕ) : Finset (Word s) := univ.image (@simplexWord s)
/-- For a nonempty menu in positive dimension an actual target word and weights attain the worst loss. -/
theorem attained_menu_loss {s : ℕ} (hs:0<s) (T:Finset (Word s)) (ht:T.Nonempty) :
    IsGreatest (cubeValues T ht) (sSup (cubeValues T ht)) := by sorry
/-- Any opposite pair has loss exactly one half in dimension at least two. -/
theorem opposite_pair_loss (hs : 2≤s) (τ : Word s) :
    sSup (cubeValues {τ,opposite τ} (insert_nonempty _ _))=1/2 := by sorry
/-- In dimension two an error below one half requires every word. -/
theorem square_strict_forces_all (T : Finset (Word 2)) (ht:T.Nonempty)
    (h : sSup (cubeValues T ht)<1/2) : T=Finset.univ := by sorry
/-- The minimum signed support score is one minus twice the worst loss. -/
theorem signed_support_minimum (hs : 0<s) (T : Finset (Word s)) (ht:T.Nonempty) :
    IsLeast (supportScores T ht) (1-2*sSup (cubeValues T ht)) := by sorry
/-- No menu with at most as many words as coordinates beats one half. -/
theorem small_menu_half {s : ℕ} (hs : 0<s) (T:Finset (Word s)) (ht:T.Nonempty) (hcard:T.card≤s) :
    1/2 ≤ sSup (cubeValues T ht) := by sorry
/-- In dimension at least three the explicit simplex menu of one more word beats one half. -/
theorem simplex_beats_half {s : ℕ} (hs : 3≤s) :
    ∃ ht : (simplexMenu s).Nonempty, (simplexMenu s).card=s+1 ∧ sSup (cubeValues (simplexMenu s) ht)<1/2 := by sorry
/-! ## Exact message length and finite entropy estimates -/
/-- Sizes of nonempty menus with worst mismatch at most D. -/
def feasibleCard (s : ℕ) (D : ℝ) (k : ℕ) : Prop :=
  ∃ T : Finset (Word s), ∃ ht : T.Nonempty, T.card=k ∧ sSup (cubeValues T ht)≤D
/-- All words together achieve every nonnegative tolerance. -/
theorem feasible_all {s : ℕ} (hs : 0<s) {D : ℝ} (hD : 0≤D) : feasibleCard s D (2^s) := by sorry
/-- The least feasible menu cardinality, which exists by the all-words bound. -/
noncomputable def K (s : ℕ) (D : ℝ) (hs : 0<s) (hD : 0≤D) : ℕ := by
  classical
  exact Nat.find (show ∃ k, feasibleCard s D k from ⟨_,feasible_all hs hD⟩)
/-- The stated cardinality is realized by a feasible menu. -/
theorem K_attained {s : ℕ} (hs : 0<s) {D : ℝ} (hD : 0≤D) : feasibleCard s D (K s D hs hD) := by sorry
/-- Every admissible menu has at least this many words. -/
theorem K_min {s k : ℕ} (hs : 0<s) {D : ℝ} (hD : 0≤D) (h : feasibleCard s D k) : K s D hs hD ≤ k := by sorry
/-- Counting Hamming balls gives a finite lower bound and the family of all words gives the upper bound. -/
theorem K_finite_bounds {s : ℕ} (hs : 0<s) {D : ℝ} (hD : 0≤D) :
    (2:ℝ)^s / (∑j∈range (⌊D*s⌋₊+1),s.choose j : ℕ) ≤ (K s D hs hD : ℝ) ∧ K s D hs hD ≤ 2^s := by sorry
/-- When the integer radius is zero the optimum is exactly the full cube. -/
theorem K_zero_radius {s : ℕ} (hs : 0<s) {D : ℝ} (hD : 0≤D) (hr : ⌊D*s⌋₊=0) :
    K s D hs hD = 2^s := by sorry
/-- Exact minimum message length in bits with unused messages permitted. -/
theorem least_fixed_bits (hs : 0<s) {D:ℝ} (hD:0≤D) :
    IsLeast {b : ℕ | ∃ k, feasibleCard s D k ∧ k≤2^b}
      ⌈Real.log (K s D hs hD)/Real.log 2⌉₊ := by sorry
/-- The shell radius divided by thirty-two times the dimension. -/
def shellDelta (s r : ℕ) : ℝ := r/(32*(s:ℝ))
/-- An integer parameter in the common-menu sampling bound. -/
def shellJ (δ : ℝ) : ℕ := ⌈8/δ*log (8/δ)⌉₊
/-- For positive integer radius and distortion strictly below one half, one menu works for all weight choices with this size bound. -/
theorem K_common_upper {s : ℕ} (hs : 0<s) {D : ℝ} (hD : 0<D) (hhalf : D<1/2)
    (hr : 0<⌊D*s⌋₊) :
    let r:=⌊D*s⌋₊
    let m:=shellJ (shellDelta s r)*s
    K s D hs hD.le ≤ ⌈2*(m:ℝ)*(2:ℝ)^s/(s.choose r:ℝ)⌉₊ := by sorry
section
set_option linter.auxLemma false
@[local instance 2000] theorem logCorrection._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
/-- Lower logarithmic Stirling correction. -/
def lowerStir : ℝ := log (√π) + log 2/2
end
section
set_option linter.auxLemma false
attribute [local instance 2000] logCorrection._proof_1
/-- Upper logarithmic Stirling correction. -/
def upperStir : ℝ := log (stirlingSeq 1) + log 2/2
end
section
set_option linter.auxLemma false
@[local instance 2000] theorem lowerCostConstant._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
/-- Explicit lower-bound correction depending on the distortion. -/
def lowerCostConstant (D : ℝ) : ℝ :=
  upperStir-2*lowerStir-(log (D/2)+log (1/2:ℝ))/2-log (1-D/(1-D))
end
section
set_option linter.auxLemma false
attribute [local instance 2000] lowerCostConstant._proof_1
/-- Binary entropy measured in bits. -/
def entropyBits (D : ℝ) : ℝ := binEntropy D / log 2
end
section
set_option linter.auxLemma false
attribute [local instance 2000] lowerCostConstant._proof_1
/-- Base-two logarithm of a positive integer. -/
def bits (n : ℕ) : ℝ := log n / log 2
end
/-- Integer bound for the sampling parameter above the dimension threshold. -/
def upperJBound (D : ℝ) : ℕ := ⌈(512/D)*log (512/D)⌉₊
section
set_option linter.auxLemma false
@[local instance 2000] theorem upperShellLoss._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
/-- Logarithmic correction from the cardinality of a Hamming shell. -/
def upperShellLoss (D : ℝ) : ℝ := -log (D/2)-lowerStir+2*upperStir
end
section
set_option linter.auxLemma false
@[local instance 2000] theorem upperCostConstant._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
/-- Explicit upper-bound correction depending on the distortion. -/
def upperCostConstant (D : ℝ) : ℝ := log (2*(upperJBound D:ℝ)+1)+upperShellLoss D
end
/-- Two finite bounds on the logarithm of the least common menu size, with the same linear entropy term. -/
theorem K_entropy_two_sided {D : ℝ} (hp : 0<D) (hh : D<1/2) (s : ℕ)
    (threshold : ⌈2/D⌉₊ ≤ s) (hs : 0<s) :
    (s*(1-entropyBits D)+bits s/2-lowerCostConstant D/log 2 ≤ bits (K s D hs hp.le)) ∧
    (bits (K s D hs hp.le) ≤ s*(1-entropyBits D)+(3/2)*bits s+upperCostConstant D/log 2) := by sorry
end StructureCompetition.Angular.WeightedCube
end
